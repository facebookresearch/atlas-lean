# Transition Kernel

The **transition kernel** of Feller's branching diffusion with diffusion coefficient `b`
and growth rate `r` (branching mechanism `ψ(u) = b u² - r u`), meant for `b > 0`: the law of
`Z_t` started at `x`.
For `t > 0` it is the compound Poisson law of a Poisson number (`poissonMeasure`) of mean `m_t x`
of independent exponential masses of rate `θ_t`: the mixture, over the Poisson law of the number
`k` of masses, of the Erlang laws `erlang k θ_t`. For `t ≤ 0` it is `δ_x`. For `b > 0`, `t ≥ 0`
and `u ≥ 0` its Laplace transform is `exp (-x v_t(u))`
(`integral_exp_neg_mul_transitionKernel`), which determines it.
