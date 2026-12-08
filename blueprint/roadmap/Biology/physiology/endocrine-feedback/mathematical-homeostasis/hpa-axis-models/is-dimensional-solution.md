# Is Dimensional Solution

The dimensional HPA axis model with pituitary glucocorticoid receptor, on
forward time: for every `T ≥ 0` the concentrations `C`, `A`, `O`, `R` of CRH,
ACTH, cortisol and pituitary glucocorticoid receptor are nonnegative (initial data
at `T = 0` included) and have derivatives
`C' = (K_c + F) / (1 + O / K_i1) - K_cd * C`,
`A' = K_a * C / (1 + O * R / K_i2) - K_ad * A`,
`R' = K_r * (O * R) ^ 2 / (K + (O * R) ^ 2) + K_cr - K_rd * R` and
`O' = K_o * A - K_od * O`, with the constants of `p`.

## Sources

- S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon, Theoretical Biology and Medical Modelling 4 (2007), 8, Eqs. (5)–(8).
