# Bar Deriv Along

The *Wirtinger derivative along `v`* of `f : E → ℂ` at `x`: `½ (Df(x) v + i Df(x) (i v))`, where
`Df(x)` is the real derivative of `f` at `x` (taken to be `0` when `f` is not real differentiable at
`x`). This is the same function as Physlib's `Physlib.Wirtinger.dWirtingerAntiDir f v x`. At points
where `f` is real differentiable and for `v` the `j`-th basis vector of `ℂⁿ`, it is the classical
`∂f/∂z̄ⱼ`.
