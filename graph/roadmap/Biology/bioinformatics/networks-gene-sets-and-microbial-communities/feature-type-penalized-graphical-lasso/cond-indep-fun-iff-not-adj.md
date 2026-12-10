# Conditional independence in the Gaussian model

If `V = (X₀, X₁, Y)` is Gaussian with
covariance `Θ⁻¹` for a positive definite `Θ`, its coordinates listed as `Fin 2 ⊕ κ` by `e`, then
`X₀` and `X₁` are conditionally independent given `Y` iff the features `e (inl 0)` and `e (inl 1)`
are not joined in the network `markovGraph Θ` (the pairwise Markov property,
`MathlibExt.Probability.Statistics.GaussianGraphicalModel.condIndepFun_iff_inv_apply_eq_zero`).

## Sources

- J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441, Section 1; A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Figure 1B.
