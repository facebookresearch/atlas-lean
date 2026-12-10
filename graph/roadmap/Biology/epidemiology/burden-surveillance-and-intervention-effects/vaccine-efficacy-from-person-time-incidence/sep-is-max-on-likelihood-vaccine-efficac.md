# Maximum likelihood estimate of the vaccine efficacy

Let `Tv, Tp > 0` be the person-time at
risk in the vaccine and control arms and `Xv` and `Xp` the numbers of cases, with `Xp > 0`,
independent Poisson counts with means `rv * Tv` and `rp * Tp`. Write the likelihood
`poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp` in the parametrization `(e, rp)` by the vaccine
efficacy `e ≤ 1` and the control-arm rate `rp > 0`, with `rv = (1 - e) * rp` (`bijOn_reparam`).
Over the pairs with `e ≤ 1` and `rp > 0`, its set of maximizers is
`{(vaccineEfficacy (Xv / Tv) (Xp / Tp), Xp / Tp)}`: it has a maximum at
`e = 1 - (Xv / Tv) / (Xp / Tp)` and `rp = Xp / Tp`, and at no other point.
