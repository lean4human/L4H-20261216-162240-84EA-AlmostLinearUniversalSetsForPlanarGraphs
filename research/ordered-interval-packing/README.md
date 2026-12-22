# Ordered packing on integer grids

For each interval, round the first admissible center up to a multiple of its grid spacing. The rounding loss is at most the spacing minus one. Advance to one beyond the new interval's right endpoint. For the list of radii and spacings, the total advance is at most the sum of twice each radius plus its spacing.

The same integer bound gives the left envelope by traversing the layers in reverse order and negating the resulting centers. The original subtrees translate to those centers. Translation preserves a descendant grid whenever its spacing divides the root spacing.

For radii and spacings $(2,4),(1,2),(3,8)$ and anchor $-11$, the right intervals are $[-10,-6],[-5,-3],[5,11]$. At anchor $11$ the left intervals are $[-14,-10],[-7,-5],[-3,3]$. The centers are multiples of their assigned spacings and the intervals have positive gaps.

Run `lean --trust=0 -DwarningAsError=true research/ordered-interval-packing/OrderedPacking.lean` in the pinned topic environment. Lean 4.35.0 verifies the rounding bound, the ordered packing, both envelopes and the descendant-grid preservation lemma.

The argument formalizes Lemma 3 of Gordon's paper. The remaining tree and forest construction and the geometric embedding are separate steps of the source proof. [Gordon's fixed edition](https://arxiv.org/pdf/2609.10916v1)

## Counting the interval family

The layer for subtree size $i$ uses spacing $2^{\lceil\log_2 i\rceil}$. For every full dyadic block from $2^k+1$ through $2^{k+1}$, the number of positive center indices summed across its layers is at most $W$. Layer one contributes $2W$. Including center zero in every layer gives the bound $n+W(2+\lceil\log_2 n\rceil)$ for the number of distinct intervals. This argument works even when $W$ is not divisible by all layer spacings.

`GordonIntervals.interval_mem_of_grid` verifies that any center in the allowed range and divisible by its layer spacing produces an interval in the finite family. In the five-layer example with $W=13$, the layer counts are $27,14,7,7,4$, for a total of $59$ and an upper bound of $70$.

Run `lean --trust=0 -DwarningAsError=true research/ordered-interval-packing/IntervalCount.lean` in the pinned topic environment. This formalizes the interval count in Section 5 of Gordon’s paper. The bound on the family is available for use once the ordered-forest representations have been constructed. [Gordon’s fixed edition](https://arxiv.org/pdf/2609.10916v1)

The original Lean proof and explanation are offered under CC BY 4.0.
