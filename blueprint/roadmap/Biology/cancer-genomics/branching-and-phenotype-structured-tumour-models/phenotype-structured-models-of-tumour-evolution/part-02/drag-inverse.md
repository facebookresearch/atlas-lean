# Closed-form drag inverse matrix

With `u_n = 1 - u_c - u_m` and `k = K_cm² S₁`, the
matrix `k⁻¹ B`, where `B` has rows
`(-K_cm u_c - K_mn (1 - u_c), u_c (K_cn - K_cm), u_c k)`,
`(u_m (K_mn - K_cm), -K_cm u_m - K_cn (1 - u_m), u_m k)` and
`(K_cm (u_c + u_m) + K_mn u_n, K_cm (u_c + u_m) + K_cn u_n, u_n k)`.

## Sources

- P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under acidosis*, arXiv:2106.15241 (2021), eq. (3.35).
