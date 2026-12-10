# Feasible D-SIR parameters

`IsFeasible B D x₀ r₀` states that every `B i j ≥ 0`, every
row sum `∑ j, B i j ≤ 1`, every `0 ≤ D i ≤ 1`, every `x₀ i ≥ 0` and `r₀ i ≥ 0`, and every
`x₀ i + r₀ i ≤ 1`.

## Sources

- Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 3 (conditions on the healing rates `Dᵢ` and the row sums `∑ⱼ Bᵢⱼ`) and Section 4, Problem 1 (initial states in `[0, 1]ⁿ` with `x(0) + r(0) ∈ [0, 1]ⁿ`).
