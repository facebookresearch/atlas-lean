# No reduced front below the minimal speed

Let `α, d > 0` and `f'(0) = F(v*_α)`. If
`σ² < 4 d f'(0)`, the reduced equation `u_τ = d u_xx + f(u)` has no travelling front of speed `σ`.
Consequently every front of nonnegative speed `σ` has `σ ≥ σ*(α) = invasionSpeed d α`. The proof
writes the profile as `φ = e^{-σ z / (2d)} w`, where `d w'' + (F(n_α(φ)) - σ² / (4d)) w = 0`, and
compares `w` with a sine near `+∞` (Sturm), which forces `φ` to change sign. The Sturm
comparison follows `MathlibExt.Biology.Dynamics.FisherKPP.not_eventually_pos_of_sq_lt`.

## Sources

- Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767), Theorem 1 (the minimal speed `σ* = 2 √(d f'(0))` of the reduced fronts).
