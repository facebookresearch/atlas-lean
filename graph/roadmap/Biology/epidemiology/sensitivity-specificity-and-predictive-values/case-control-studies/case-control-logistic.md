# Case-control sampling shifts only the logistic intercept

**Case-control sampling shifts only the logistic intercept** (Prentice and Pyke 1979). Let
`μ` be a probability measure on `Ω`, let `X : Ω → 𝒳` be any function with features `φ : 𝒳 → ℝ^K`
(no measurability or finiteness assumption on `X` or `𝒳`), let `D` (diseased) be a measurable
event, and let `S` (sampled) be any subset of `Ω` (not required to be measurable). Let `π₁ > 0`
and `π₀ > 0` (the upper bounds `≤ 1` follow by monotonicity on any positive-mass fibre and are not
separate inputs). Assume:
* the logistic incidence identity on fibres:
  `μ.real (D ∩ {X = x}) = σ(α + β ⬝ φ(x)) * μ.real {X = x}` for every `x`;
* sampling depends on disease status only:
  `μ.real (S ∩ D ∩ {X = x}) = π₁ * μ.real (D ∩ {X = x})` and
  `μ.real (S ∩ Dᶜ ∩ {X = x}) = π₀ * μ.real (Dᶜ ∩ {X = x})` for every `x`.

Then for every covariate value `x` with `μ.real {X = x} > 0`, the outer-measure ratio
`μ.real (D ∩ S ∩ {X = x}) / μ.real (S ∩ {X = x})` equals `σ(α + log (π₁ / π₀) + β ⬝ φ(x))`
(interpretable as the conditional disease probability among the sampled when `S` and `{X = x}`
are measurable). Here `σ` is the logistic function `Real.sigmoid`.

## Sources

- Prentice and Pyke (1979).
