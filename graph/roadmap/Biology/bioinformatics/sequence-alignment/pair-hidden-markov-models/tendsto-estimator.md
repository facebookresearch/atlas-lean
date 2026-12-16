# Consistency of the maximum-criterion estimator

**Consistency of the maximum-criterion estimator** (Arribas-Gil and Matias 2011, Corollary, part
i). Let `α` be finite, `P` a probability measure, `θ₀ ∈ Θ₀` (`InThetaZero`), and let `e`, `x`, `y`
have the law of `θ₀` (`IsPathLaw θ₀ P e x y`). Let `θb : B → Param α` be a continuous
parametrization (`ContinuousParam`) into parameters whose rows of `π` and laws have total mass `1`
(`Param.IsStochastic`) and that satisfy (i)–(iii), let `δ > 0` with `B_δ = {β | (θb β).Ge δ}`
compact, let `β₀ ∈ B_δ` with `θb β₀ = θ₀`, let `W β` be the limit of
`t⁻¹ ∫ (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P` for every `β ∈ B_δ`, and assume that
`W β < W β₀` for every `β ∈ B_δ` other than `β₀`. Let `est xs ys ∈ B_δ` maximize
`β ↦ (θb β).criterion xs ys` over `B_δ`, for all sequences `xs`, `ys`. Then almost surely the
estimates `est` of the two rows of `pathAlignment (e ω) (x ω) (y ω) t` converge to `β₀` as `t` tends
to infinity.

## Sources

- A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Corollary, part i). The compactness of `B_δ` is a hypothesis here.
