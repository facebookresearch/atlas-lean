# Predictive Next State

For a measure `μ` on `Ω`, a random kernel `Θ`, an action `a` and a state `s`, the measure
`B ↦ ∫ Θ(ω)_{as·}(B) dμ(ω)` on `S` when `ω ↦ Θ(ω)_{as·}` is measurable, or more generally agrees
`μ`-almost everywhere with a measurable map; otherwise the zero measure if `μ = 0`, and, if
`μ ≠ 0`, a fixed measure on `S` that the definition leaves unspecified. For the posterior it is
the posterior predictive law of the next state, whose singleton values, for measurable rows and
singletons as in the theorem, are `p(s' | a, s, d) = E[Θ_{ass'} | d]`, which Little and Sommer
(2013, Section 2.3, Eq. 5) give as the Bayesian estimate.
