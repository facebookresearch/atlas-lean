# Constant hazard and its inversion

If the hazard is constant, `λ u = c`, on the calendar
interval `[T - a, T]` of the life of a person of age `a ≥ 0` at time `T` (in particular if
`λ ≡ c`), then `P(a, T) = probEverInfected λ a T = 1 - e^{-c a}`, and, if `a > 0`,
`c = -ln (1 - P(a, T)) / a`. It is the classical inversion that estimates a constant hazard from
the proportion infected at age `a`, as in a tuberculin skin test survey of children of mean age
`a`.

R. M. G. J. Houben and P. J. Dodd, PLoS Medicine 13 (2016), e1002152, S1 Text, “Uncertainty in
ARI estimates from TST surveys”, where the probability of infection at age `a` under a constant
force of infection `λ` is `1 - e^{-λ a}`.
