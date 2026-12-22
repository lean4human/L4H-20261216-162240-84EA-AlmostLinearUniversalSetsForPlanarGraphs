import Mathlib

namespace GordonIntervals

/-- The spacing of the layer for subtree size `i`. -/
def spacing (i : ℕ) : ℕ := 2 ^ Nat.clog 2 i

/-- The number of positive center indices across the first `n` layers. -/
def positiveCenters (W n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, 2 * W / spacing i

theorem spacing_on_block {i k : ℕ} (lower : 2 ^ k < i) (upper : i ≤ 2 ^ (k + 1)) :
    spacing i = 2 ^ (k + 1) := by
  have hle : Nat.clog 2 i ≤ k + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 upper
  have hlt : k < Nat.clog 2 i :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 lower
  simp [spacing, show Nat.clog 2 i = k + 1 by omega]

theorem positiveCenters_at_powers (W k : ℕ) :
    positiveCenters W (2 ^ k) ≤ W * (2 + k) := by
  induction k with
  | zero => simp [positiveCenters, spacing, Nat.mul_comm]
  | succ k ih =>
    have partition : Finset.Icc 1 (2 ^ (k + 1)) =
        Finset.Icc 1 (2 ^ k) ∪ Finset.Ioc (2 ^ k) (2 ^ (k + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hp : 0 < (2 : ℕ)^k := pow_pos (by decide) _
      rw [pow_succ]
      omega
    have disjoint : Disjoint (Finset.Icc 1 (2 ^ k))
        (Finset.Ioc (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (not_lt_of_ge (Finset.mem_Icc.mp hi).2) (Finset.mem_Ioc.mp hj).1
    have block :
        (∑ i ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), 2 * W / spacing i) =
          2 ^ k * (2 * W / 2 ^ (k + 1)) := by
      calc
        _ = ∑ _i ∈ Finset.Ioc (2 ^ k) (2 ^ (k + 1)), 2 * W / 2 ^ (k + 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          obtain ⟨lower, upper⟩ := Finset.mem_Ioc.mp hi
          rw [spacing_on_block lower upper]
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
          congr 1
          simp [pow_succ, Nat.mul_two]
    have hblock : 2 ^ k * (2 * W / 2 ^ (k + 1)) ≤ W := by
      have twice : (2 ^ k * (2 * W / 2 ^ (k + 1))) * 2 ≤ 2 * W := by
        calc
          _ = (2 * W / 2 ^ (k + 1)) * 2 ^ (k + 1) := by rw [pow_succ]; ac_rfl
          _ ≤ _ := Nat.div_mul_le_self _ _
      omega
    change positiveCenters W (2 ^ (k + 1)) ≤ W * (2 + (k + 1))
    unfold positiveCenters
    rw [partition, Finset.sum_union disjoint, block]
    change positiveCenters W (2 ^ k) + 2 ^ k * (2 * W / 2 ^ (k + 1)) ≤ _
    rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add ih hblock

theorem positiveCenters_bound (W n : ℕ) :
    positiveCenters W n ≤ W * (2 + Nat.clog 2 n) := by
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (2 ^ Nat.clog 2 n) := by
    intro i hi
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hl, hr.trans (Nat.le_pow_clog (by decide) n)⟩
  refine le_trans ?_ (positiveCenters_at_powers W (Nat.clog 2 n))
  unfold positiveCenters
  exact Finset.sum_le_sum_of_subset hsub

/-- The actual family can have repeated endpoint pairs when different layers
have the same radius. Taking a union counts any such pair only once. -/
def intervalFamily (radius : ℕ → ℤ) (W n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 n).biUnion fun i =>
    (Finset.range (1 + 2 * W / spacing i)).image fun j =>
      let center : ℤ := (j * spacing i : ℕ)
      (center - radius i, center + radius i)

theorem interval_mem_of_grid {radius : ℕ → ℤ} {W n i center : ℕ}
    (layer : i ∈ Finset.Icc 1 n) (grid : spacing i ∣ center) (bound : center ≤ 2 * W) :
    ((center : ℤ) - radius i, (center : ℤ) + radius i) ∈ intervalFamily radius W n := by
  classical
  obtain ⟨j, hj⟩ := grid
  have center_eq : j * spacing i = center := by
    simpa only [Nat.mul_comm] using hj.symm
  have denominator_pos : 0 < spacing i := pow_pos (by decide) _
  have hjle : j ≤ 2 * W / spacing i := (Nat.le_div_iff_mul_le denominator_pos).2
    (by simpa only [center_eq] using bound)
  apply Finset.mem_biUnion.mpr
  refine ⟨i, layer, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩⟩
  simp only [center_eq]

theorem card_intervalFamily (radius : ℕ → ℤ) (W n : ℕ) :
    (intervalFamily radius W n).card ≤ n + W * (2 + Nat.clog 2 n) := by
  classical
  unfold intervalFamily
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 n, (1 + 2 * W / spacing i) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
      intro i _
      trans (Finset.range (1 + 2 * W / spacing i)).card
      · exact Finset.card_image_le
      · exact le_of_eq (Finset.card_range _)
    _ = n + positiveCenters W n := by
      rw [Finset.sum_add_distrib]
      simp [positiveCenters, Nat.card_Icc]
    _ ≤ _ := Nat.add_le_add_left (positiveCenters_bound W n) n

end GordonIntervals
