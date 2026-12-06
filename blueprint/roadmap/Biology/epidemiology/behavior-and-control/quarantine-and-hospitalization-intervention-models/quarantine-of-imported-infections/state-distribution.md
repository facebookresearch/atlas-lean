# State Distribution

Evolution of an initial column distribution by `exp(t T)`.
The existing CTMC API uses row generators, so this is computed as
`C₀ ᵥ* ctmcTransition Tᵀ t`; `Matrix.exp_transpose` and `Matrix.vecMul_transpose`
identify it with `exp(t T) *ᵥ C₀`.
