# Optimality conditions

For nonnegative penalties, a symmetric `S` and a positive definite
`Θ`, `Θ` minimizes Equation (1) iff `Θ⁻¹ - S - Λ ⊙ Γ = 0` for some `Γ` with `Γ r c = sign Θ r c`
where `Θ r c ≠ 0` and `Γ r c ∈ [-1, 1]` where `Θ r c = 0`.

## Sources

- J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441, Section 2 (the sub-gradient equation, with the penalty matrix `Λ` of A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Equation (2)).
