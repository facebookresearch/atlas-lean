# Upper bound for Bayesian-admissible mechanisms

For independent buyers with
`IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ` or a point mass at
`v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ` nonincreasing
(ties allowed), every mechanism with `IsBayesianAdmissible ν p x` (incentive compatibility at almost
every type against every nonnegative report, interim individual rationality at almost every type,
jointly integrable payments with integrable report slices on `[0, ∞)`) has expected total payment
`∫ t, ∑ i, x t i ∂(Measure.pi ν)` at most `sequentialPostedPriceRevenue ν σ v`. Payments may be
negative.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”, arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020).
