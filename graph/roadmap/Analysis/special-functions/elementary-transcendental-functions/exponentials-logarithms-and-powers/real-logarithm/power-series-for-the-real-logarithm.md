# Power series for the real logarithm

For every real $x$ with $|x|<1$, the series below converges absolutely and has sum

$$
\sum_{k=1}^{\infty}\frac{x^k}{k}=-\log(1-x),
$$

where $\log$ is the natural logarithm.

## Sources

- Mathlib, [`Real.hasSum_pow_div_log_of_abs_lt_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L352 "Real.hasSum_pow_div_log_of_abs_lt_one").
