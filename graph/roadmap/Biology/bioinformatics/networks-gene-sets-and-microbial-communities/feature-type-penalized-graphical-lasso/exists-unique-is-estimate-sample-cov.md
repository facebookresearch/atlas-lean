# Existence for sample covariances

For `n` samples (rows of `X`) of features `Fin p` with
genes and types, none of them constant across the samples, and nonzero `λ_s`, `λ_tt`, `λ_ti` and
`λ_ii`, Equation (1) with `S` the sample covariance has exactly one minimizer, whatever `λ_d`. For
`n ≤ p` this `S` is singular, and then the unpenalized problem has no minimizer
(`not_isEstimate_zero_sampleCov`).

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods, "Per-tissue Transcriptome-Wide Networks", Equation (1), and Results, "Reconstructing Transcriptome-Wide Networks across human tissues".
