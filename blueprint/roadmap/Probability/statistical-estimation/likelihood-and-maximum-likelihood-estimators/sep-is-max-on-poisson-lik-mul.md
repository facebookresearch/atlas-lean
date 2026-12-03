# Maximum likelihood estimate of a Poisson rate

Let `T > 0` be an exposure and `X` a count,
Poisson with mean `r * T`. Over rates `r ≥ 0`, the set of maximizers of the likelihood
`r ↦ poissonLik (r * T) X`, which is `e^{-rT} (rT)^X / X!`, is `{X / T}`: the likelihood has a
maximum at `X / T` and at no other rate. For `X = 0` this is the boundary rate `0`. The kernel
`r ↦ e^{-rT} (rT)^X`, which is `X!` times the likelihood, has the same set of maximizers
(`sep_isMaxOn_exp_neg_mul_pow`).
