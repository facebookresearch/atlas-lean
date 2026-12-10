# Relaxation towards a convergent input

Let `a > 0`. If `u` has derivative
`a * (w t - u t)` at every `t ≥ 0` and `w t → L` as `t → ∞`, then `u t → L`.

## Sources

- standard; not stated in the cited references. From a time `T ≥ 0` after which `|w - L| < ε / 2`, the functions `u - L - ε / 2` and `L - ε / 2 - u` satisfy `v' ≤ -a v`, so they decay like `exp (-a (t - T))` (`le_exp_mul_of_hasDerivWithinAt_Ici`).
