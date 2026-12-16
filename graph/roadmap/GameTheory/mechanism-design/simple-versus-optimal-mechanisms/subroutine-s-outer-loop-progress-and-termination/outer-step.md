# Outer step

For a finite set `s`, `k ∈ s`, functions `Ψ i, Ψb i : ℝ → ℝ` and reals `v i, d i, ub, D,
Ds`, let the following hold for `i ∈ s`: `0 < Ψ i (v i)`, `0 < v i`, `v i ≤ v k`, `0 ≤ d i`, `Ψb
i p = Ψ i p - d i` for `p ∈ (0, ub]` when `0 < d i`, `Ψb i = Ψ i` when `d i = 0`, and `0 ≤ Ψ i
p` and `0 ≤ Ψb i p` for every `p > 0`. Let also `v k ≤ ub`, `0 < Ds`, `D = min Ds (∑ i ∈ s, Ψ i
(v k))` and `∑ i ∈ s, d i = D`. Then, with `s' = s.filter (fun i => 0 < Ψb i (v i))`: `0 < D`,
`∑ i ∈ s', Ψb i (v i) = ∑ i ∈ s, Ψ i (v i) - D` and `s'.card ≤ s.card`. Moreover, either `D =
Ds`, or `D < Ds`, `D = ∑ i ∈ s, Ψ i (v k)`, `Ψb k (v k) = 0` and `s'.card < s.card`.
