# Concentration of the posterior

**Concentration of the posterior** (Arribas-Gil and Matias 2011, Corollary, part ii). Let `α` be
finite, `P` a probability measure, `θ₀ ∈ Θ₀` (`InThetaZero`), and let `e`, `x`, `y` have the law of
`θ₀` (`IsPathLaw θ₀ P e x y`). Let `θb : B → Param α` be a continuous parametrization
(`ContinuousParam`) into parameters whose rows of `π` and laws have total mass `1`
(`Param.IsStochastic`) and that satisfy (i)–(iii), with `B` carrying a measurable structure
containing the open sets. Let `δ > 0` with `B_δ = {β | (θb β).Ge δ}` compact, let `β₀ ∈ B_δ` with
`θb β₀ = θ₀`, let `W β` be the limit of `t⁻¹ ∫ (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P` for
every `β ∈ B_δ`, and assume that `W β < W β₀` for every `β ∈ B_δ` other than `β₀`. Let `ν` be a
probability measure on `B` with `ν (B_δᶜ) = 0` that gives positive mass to every neighbourhood of
`β₀`. Then almost surely, for every bounded continuous `m : B → ℝ`, the posterior mean
`∫ m Q dν / ∫ Q dν` of `m` converges to `m β₀`, where `Q β = (θb β).toHMM.likelihood` of the two
rows of `pathAlignment (e ω) (x ω) (y ω) t`; that is, the posterior laws converge weakly to the
point mass at `β₀`.

## Sources

- A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Corollary, part ii). The compactness of `B_δ` is a hypothesis here.
