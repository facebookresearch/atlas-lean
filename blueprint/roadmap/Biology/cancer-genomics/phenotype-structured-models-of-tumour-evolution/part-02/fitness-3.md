# Fitness-generating function of resistant cells

**Fitness-generating function of resistant cells** (Satouri, Rezaei and Staňková 2025,
equation (3)). The per-capita growth rate of a resistant cell with resistance strategy `v` among
`x_S` sensitive and `x_R` resistant cells,

`G(v, x) = r_max e^{-g v} (1 - (α_RS x_S + α_RR x_R) / K) - d - m / (k + b v)`:

resistance lowers the growth rate through the cost `g` and the drug-induced death rate
`m / (k + b v)` through the benefit `b`. The formula is evaluated at all real parameters and
arguments; where `K = 0` or `k + b v = 0`, outside the model's range (`K > 0`, `k ≥ 1`, `b > 0`,
`v ≥ 0`), Lean's convention `x / 0 = 0` applies to the division.
