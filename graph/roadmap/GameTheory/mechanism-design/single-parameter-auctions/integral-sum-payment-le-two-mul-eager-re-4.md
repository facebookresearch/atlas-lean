# Factor two at monopoly quantiles, given per-bidder upper bounds

Let the laws `ν i` be
regular probability laws on `[0, ∞)`, and let `m i ∈ (0, 1]` be the largest maximizing quantile of
bidder `i`'s revenue curve (`hmax`, `hstrict`). For a mechanism `(p, x)` with measurable allocations
in `[0, 1]`, total allocation at most `1`, integrable payments and the per-bidder upper bound
`∫ xᵢ ≤ Rᵢ(0⁺) + ∫_{(0, 1]} Rᵢ'(q) Pᵢ(quantilePrice (ν i) q) dq`, where `Rᵢ` is bidder `i`'s revenue
curve, `Rᵢ'` its right slope and `Pᵢ` its interim allocation (an assumed inequality; the
incentive-compatible, individually rational variants of this theorem supply it), its expected
revenue is at most `2 · eagerReserveRevenue (Measure.pi ν) r` with
`r i = quantilePrice (ν i) (m i)`, the price at the largest maximizing quantile.

Source version: Hartline and Roughgarden (EC 2009, §3.2, Theorem 3.7) prove that, in matroid
environments with independent regular valuations having continuous densities positive on an
interval support, VCG with monopoly reserves `φᵢ⁻¹(0)` is a 2-approximation to the optimal
expected revenue. This statement is a single-item version for raw-regular laws (concave raw
revenue curve on `(0, 1]`), which allows atoms and unbounded supports; it is not their theorem.
