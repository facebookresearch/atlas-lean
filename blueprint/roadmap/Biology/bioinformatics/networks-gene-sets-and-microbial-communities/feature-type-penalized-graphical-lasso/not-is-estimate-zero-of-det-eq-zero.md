# Without penalties a singular `S` has no estimate

If `det S = 0`, no positive definite `Θ`
minimizes `-log det Θ + tr (S Θ)`. For `S v = 0` with `v ≠ 0`, the positive definite `Θ + v vᵀ` has
the same trace term and the larger determinant `det Θ · (1 + vᵀ Θ⁻¹ v)`.

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results, "Reconstructing Transcriptome-Wide Networks across human tissues", and Methods, "Data from the GTEx project" (6000 TE and 9000 IR features per tissue from at most 449 individuals, so fewer samples than features).
