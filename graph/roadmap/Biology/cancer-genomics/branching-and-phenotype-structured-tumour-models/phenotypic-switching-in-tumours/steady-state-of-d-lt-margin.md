# A sufficient condition for existence and stability

For constant doses `u, v ≥ 0` with
`b e^α - μ - β u - γ v > d` (`α = Params.logRatio u`), the margin `b e^α - μ - β u - γ v` is
positive, so the positive steady state `(N̄₁, N̄₂, K̄) = Params.steadyState u v` exists
(`Params.existsUnique_steadyState_iff`), its tumour volume satisfies `N̄₁ + N̄₂ = K̄ e^α > 1`
(`K̄ = Params.capacity u v`, `Params.steadyState_add`), and its Jacobian is Hurwitz.

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix, Proposition 5 and condition (8).
