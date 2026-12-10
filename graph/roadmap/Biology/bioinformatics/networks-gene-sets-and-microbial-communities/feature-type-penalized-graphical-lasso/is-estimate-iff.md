# Equation (1) is a weighted graphical lasso

`Θ` minimizes `-log det Θ + tr (S Θ) + ‖Λ ∘ Θ‖₁`
iff it maximizes `log det Θ - tr (S Θ) - ∑ |Λ r c| |Θ r c|`, the graphical lasso with penalty matrix
`|Λ|`.

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods, "Per-tissue Transcriptome-Wide Networks", Equation (1); J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441, Section 2.
