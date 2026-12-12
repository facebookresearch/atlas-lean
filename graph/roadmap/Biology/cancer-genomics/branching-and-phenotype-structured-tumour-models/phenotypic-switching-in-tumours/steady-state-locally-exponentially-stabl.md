# The steady state is locally exponentially stable

For constant doses `u, v ≥ 0` with
`b e^α - μ - β u - γ v > 0` (`α = Params.logRatio u`), there are `δ, C, r > 0` such that every
initial state `x₀` with `‖x₀ - (N̄₁, N̄₂, K̄)‖ < δ` (sup norm, `Params.steadyState u v`) starts a
solution of `x' = f(u, v, x)` (`f = Params.field`) defined for all `t ≥ 0`, and every such solution
with `x(0) = x₀` satisfies `‖x(t) - (N̄₁, N̄₂, K̄)‖ ≤ C e^{-r t} ‖x₀ - (N̄₁, N̄₂, K̄)‖` for all
`t ≥ 0`.

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix, Proposition 4 (local stability), with the correction of `Params.isHurwitz_jacobian`; Lyapunov's indirect method is `MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt` and existence is `Params.exists_forall_hasDerivAt`.
