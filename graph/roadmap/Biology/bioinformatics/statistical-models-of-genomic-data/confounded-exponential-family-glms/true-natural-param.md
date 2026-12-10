# True natural parameters of a random sample

For a random design `X`, random latent factors
`W` (orthogonal to `x`, `E[w xᵀ] = 0`, in the sampling model `IsConfoundedSample`) and parameters
`B`, `Γ` and `D` (the source's `B*`, `Γ*` and `D*`), `Θ* = X (B + Γ D)ᵀ + W Γᵀ`, which is
`X Bᵀ + Z Γᵀ` for the confounders `Z = X Dᵀ + W` (`trueNaturalParam_eq`).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3.
