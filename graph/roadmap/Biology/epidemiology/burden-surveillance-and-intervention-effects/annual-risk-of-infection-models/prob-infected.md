# Probability of infection under the hazard model

Let `μ` be a probability measure, and
let `τ` be the time of a person's first infection and `D` the time at which they die or emigrate,
measurable and independent. Let the hazard `λ = hazard` be locally integrable, and let the
person be of age `a ≥ 0` at time `T`, born at `T - a`. Suppose that they are uninfected at birth
and are infected at rate `λ` while uninfected: for every `t ∈ [T - a, T]`,
`μ(τ ≤ t) = ∫ u in T - a..t, λ u * μ(τ > u)`, that is, `τ` puts no mass at or before `T - a`
and has the density `λ u * μ(τ > u)` on `(T - a, T]`, the density of a time with hazard `λ`
(`ProbabilityTheory.exists_measurable_hazard` builds such a time for every nonnegative, locally
integrable hazard). Suppose also that they are alive at `T` with positive probability,
`μ(D > T) ≠ 0`. Then, with `H(s, t) = ∫ v in s..t, λ v`:

* the uninfected state survives as a pure death process with rate `λ`:
  `μ(τ > t) = exp (-H(T - a, t))` for every `t ∈ [T - a, T]`;
* given that they are alive at `T`, the probability that they have been infected, and so,
  infection being lifelong, that they are infected at `T`, is
  `μ(τ ≤ T | D > T) = P(a, T) = probEverInfected λ a T`;
* for every year `[u, u + 1] ⊆ [T - a, T]`, the probability of infection during the year for
  someone uninfected at its start is `μ(τ ≤ u + 1 | τ > u) = 1 - exp (-H(u, u + 1))`, the annual
  risk of infection of `annual_risk`.

The model is that of R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152,
Methods, and S1 Text, “Modelling LTBI burden given ARI”.
