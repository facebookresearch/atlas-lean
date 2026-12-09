# Is Scaled Solution

The dimensionless form of the receptor model, on forward time: for every
`t ≥ 0` the scaled concentrations `c`, `a`, `o`, `r` of CRH, ACTH, cortisol and
pituitary glucocorticoid receptor are nonnegative (initial data at `t = 0`
included) and have derivatives
`c' = (1 + f) / (1 + o / k_i1) - k_cd * c`,
`a' = c / (1 + o * r / k_i2) - k_ad * a`,
`r' = (o * r) ^ 2 / (k + (o * r) ^ 2) + k_cr - k_rd * r` and `o' = a - o`,
with the constants of `q`.

## Sources

- S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon, Theoretical Biology and Medical Modelling 4 (2007), 8, scaled equations (9)–(12).
