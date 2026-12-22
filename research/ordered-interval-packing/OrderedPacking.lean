import Mathlib.Tactic

namespace Gordon

structure Layer where
  radius : ℤ
  nonnegative : 0 ≤ radius
  spacing : ℤ
  positive : 0 < spacing

def Layer.cost (layer : Layer) : ℤ := 2 * layer.radius + layer.spacing

def budget (layers : List Layer) : ℤ := (layers.map Layer.cost).sum

inductive OrderedPacking : List Layer → List ℤ → ℤ → ℤ → Prop
  | empty (next : ℤ) : OrderedPacking [] [] next next
  | cons {layer : Layer} {layers : List Layer} {center start finish : ℤ} {centers : List ℤ}
      (aligned : layer.spacing ∣ center) (left : start ≤ center - layer.radius)
      (rest : OrderedPacking layers centers (center + layer.radius + 1) finish) :
      OrderedPacking (layer :: layers) (center :: centers) start finish

/-- A multiple of a positive integer is available at or just above any
integer coordinate. The rounding loss is at most one less than the spacing. -/
theorem aligned_ceiling (x c : ℤ) (positive : 0 < c) :
    ∃ u : ℤ, c ∣ u ∧ x ≤ u ∧ u ≤ x + c - 1 := by
  let top := x + c - 1
  let u := c * (top / c)
  have identity := Int.emod_add_mul_ediv top c
  have lower := Int.emod_nonneg top positive.ne'
  have upper := Int.emod_lt_of_pos top positive
  refine ⟨u, ⟨top / c, rfl⟩, ?_, ?_⟩
  · change top % c + u = top at identity
    have topValue : top = x + c - 1 := rfl
    omega
  · change u ≤ top
    change top % c + u = top at identity
    omega

/-- The first free position after the placement advances by at most the
sum of the costs. Consecutive root intervals leave a positive gap. -/
theorem ordered_packing (layers : List Layer) (start : ℤ) :
    ∃ centers finish, OrderedPacking layers centers start finish ∧ finish ≤ start + budget layers := by
  induction layers generalizing start with
  | nil =>
    exact ⟨[], start, .empty start, by simp [budget]⟩
  | cons layer layers ih =>
    obtain ⟨center, aligned, left, upper⟩ :=
      aligned_ceiling (start + layer.radius) layer.spacing layer.positive
    obtain ⟨centers, finish, packed, finalBound⟩ := ih (center + layer.radius + 1)
    refine ⟨center :: centers, finish, .cons aligned (by omega) packed, ?_⟩
    simp only [budget, List.map_cons, List.sum_cons, Layer.cost] at *
    omega

/-- A translation aligned to the root spacing preserves every descendant
grid whose spacing divides the root spacing. -/
theorem translate_aligned_descendant {descendant root midpoint shift : ℤ}
    (divides : descendant ∣ root) (aligned : descendant ∣ midpoint)
    (translation : root ∣ shift) : descendant ∣ midpoint + shift :=
  dvd_add aligned (divides.trans translation)

theorem OrderedPacking.length_eq {layers : List Layer} {centers : List ℤ}
    {start finish : ℤ} (packing : OrderedPacking layers centers start finish) :
    centers.length = layers.length := by
  induction packing with
  | empty => rfl
  | cons _ _ _ ih => simpa using congrArg Nat.succ ih

private theorem OrderedPacking.start_le_finish {layers : List Layer} {centers : List ℤ}
    {start finish : ℤ} (packing : OrderedPacking layers centers start finish) :
    start ≤ finish := by
  induction packing with
  | empty => exact le_rfl
  | @cons layer _ center start finish _ _ left _ ih =>
    have nonnegative := layer.nonnegative
    omega

/-- Every packed root lies in the envelope from the initial position to
one before the final free position. -/
theorem OrderedPacking.within_envelope {layers : List Layer} {centers : List ℤ}
    {start finish : ℤ} (packing : OrderedPacking layers centers start finish) :
    ∀ pair ∈ layers.zip centers,
      start ≤ pair.2 - pair.1.radius ∧ pair.2 + pair.1.radius < finish := by
  induction packing with
  | empty => simp
  | @cons layer layers center start finish centers aligned left rest ih =>
    intro pair included
    rw [List.zip_cons_cons, List.mem_cons] at included
    have advances : start ≤ center + layer.radius + 1 := by
      have nonnegative := layer.nonnegative
      omega
    rcases included with rfl | included
    · refine ⟨left, ?_⟩
      have nextBound := rest.start_le_finish
      change center + layer.radius < finish
      omega
    · exact ⟨advances.trans (ih pair included).1, (ih pair included).2⟩


/-- The right-hand interval is the envelope in Lemma 3. -/
theorem right_envelope (layers : List Layer) (z : ℤ) :
    ∃ centers finish, OrderedPacking layers centers (z + 1) finish ∧
      ∀ pair ∈ layers.zip centers,
        z + 1 ≤ pair.2 - pair.1.radius ∧ pair.2 + pair.1.radius ≤ z + budget layers := by
  obtain ⟨centers, finish, packing, bound⟩ := ordered_packing layers (z + 1)
  refine ⟨centers, finish, packing, ?_⟩
  intro pair member
  obtain ⟨left, right⟩ := packing.within_envelope pair member
  exact ⟨left, by omega⟩

/-- Packing the reversed list and negating its centers gives the left-hand
envelope. Only the centers change. Each subtree is translated. -/
theorem left_envelope (layers : List Layer) (z : ℤ) :
    ∃ centers finish, OrderedPacking layers.reverse centers (-z + 1) finish ∧
      ∀ pair ∈ layers.reverse.zip centers,
        z - budget layers ≤ -pair.2 - pair.1.radius ∧
          -pair.2 + pair.1.radius ≤ z - 1 := by
  obtain ⟨centers, finish, packing, bounds⟩ := right_envelope layers.reverse (-z)
  have sameBudget : budget layers.reverse = budget layers := by
    simp [budget, List.map_reverse, List.sum_reverse]
  refine ⟨centers, finish, packing, ?_⟩
  intro pair member
  obtain ⟨left, right⟩ := bounds pair member
  rw [sameBudget] at right
  constructor <;> omega

end Gordon

#print axioms Gordon.aligned_ceiling
#print axioms Gordon.ordered_packing
#print axioms Gordon.OrderedPacking.within_envelope

#print axioms Gordon.right_envelope
#print axioms Gordon.left_envelope
