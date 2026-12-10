# Is Decision Process

Specification of the random pair `D = (C, T)` of boundary choice and decision time, with
`Sum.inl true` for the upper boundary, `Sum.inl false` for the lower one and `Sum.inr ()` for an
undefined choice. `D` is almost everywhere measurable, and `T` is the decision time at every
outcome. Almost surely: `X_0 = z`; the choice is undefined exactly when `T = ⊤`; at a finite `T`
the choice is upper if and only if `X_T = a` and lower if and only if `X_T = 0`; from time `T`
on, the stopped evidence stays at the chosen boundary; and `D = (lower, 0)` if `z = 0` and
`D = (upper, 0)` if `z = a`. For all `t, h ≥ 0`, `X_{t + h} - X_t` is Gaussian with mean `v h`
and variance `s² h`.
