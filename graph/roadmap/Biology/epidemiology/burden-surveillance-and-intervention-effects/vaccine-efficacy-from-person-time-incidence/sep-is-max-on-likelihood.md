# Maximum likelihood estimates of the two rates

Let `Tv, Tp > 0` be the person-time at risk
in the vaccine and control arms and `Xv` and `Xp` the numbers of cases, with `Xp > 0`, independent
Poisson counts with means `rv * Tv` and `rp * Tp`, so that the likelihood of the rates is
`poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp`. On the parameter space `rv ≥ 0`, `rp > 0`, the
set of maximizers of the likelihood is `{(Xv / Tv, Xp / Tp)}`: the likelihood has a maximum at
`(Xv / Tv, Xp / Tp)` and at no other point.
