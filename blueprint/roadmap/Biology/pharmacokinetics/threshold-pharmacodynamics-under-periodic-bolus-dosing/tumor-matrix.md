# Tumor compartment matrix under a frozen drug effect

The matrix `A` of the linear system
`x' = A x` whose state lists the proliferating cells `x₁` and the transit compartments
`x₂, …, xₙ` as `x 0, …, x (n - 1)`, at proliferation rate `β₁`, transit rate `k₁` and drug
effect `g`: `A 0 0 = β₁ - g`, `A 1 0 = g`, `A i i = -k₁` for `i ≥ 1`, `A (i + 1) i = k₁` for
`i ≥ 1`, and every other entry is `0`.

## Sources

- X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in therapeutic response study for different dosing regimens: a modeling study of drug effects on tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eqs. (3)–(7) and the matrix (43) of Appendix A.
