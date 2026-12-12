# Multi Buyer selection

For a finite set `s`, antitone functions `Ψ i : ℝ → ℝ` (`i ∈ s`) vanishing on `(u, ∞)`,
reals `D > 0` and `v ≤ u` with `D ≤ ∑ i ∈ s, Ψ i v`: putting `ub = selectTotal s Ψ D v u`, `v ≤
ub ≤ u`, `D ≤ ∑ i ∈ s, Ψ i p` on `[v, ub)`, `∑ i ∈ s, Ψ i p < D` on `(ub, ∞)`, `∑ i ∈ s,
Function.rightLim (Ψ i) ub ≤ D ≤ ∑ i ∈ s, Function.leftLim (Ψ i) ub`, and there exist shares `d
: ι → ℝ` with `Function.rightLim (Ψ i) ub ≤ d i ≤ Function.leftLim (Ψ i) ub`, `∑ i ∈ s, d i =
D`, `d i ≤ Ψ i q` for `q < ub`, `Ψ i p ≤ d i` for `p > ub`, and `d i = Ψ i ub` for `i ∉ jumpSet
s Ψ ub`.
