# Mean Size

The formula `ȳ(t) = (k / ρ) (e^{r t} - 1)` with `k = lam / b`, `ρ = 1 - d / b` and
`r = b - d`. For `0 ≤ d < b` and `t ≥ 0` it is the mean clone size in the seeding model with
`lam > 0` (`IsClonalSeeding.integral_cloneSize`). It does not cover the critical case `b = d`,
where it is `0` (as `e^{r t} - 1 = 0`) rather than the critical mean `lam t`.
