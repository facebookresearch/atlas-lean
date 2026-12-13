# Critical scaling limit of the waiting time for `k` mutations

Let `d ≥ 1`, `k ≥ 2` and
`c_1, …, c_k > 0` (`c i` for `i : Fin k`). For each `n`, let `N n > 0` be the volume of the
torus `Torus L d` of side `L = (N n)^{1/d}`, let the speed `α n` and the rates `μ n i` be
positive, and let `M n` be the model on that torus with rates `μ n` under a probability measure
`P n` (`IsMutationModel`). Let `M'` be the model on the unit torus `Torus 1 d` with rates `c`
under a probability measure `P'`. Assume `N n → ∞` and
`μ n i (N n)^{(d+1)/d} / α n → c i` for every `i`. Then the rescaled waiting times
`(α n / (N n)^{1/d}) σ_k`, with `σ_k` for speed `α n`, converge in distribution to the waiting
time `Z_{d,k}(c_1, …, c_k)` of `M'` for speed `1`; in particular all of them are a.e.
measurable.

## Sources

- J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020), Theorem 12, and Section 3 (Case 3, `μ_i = μ ≍ α / N^{(d+1)/d}`).
