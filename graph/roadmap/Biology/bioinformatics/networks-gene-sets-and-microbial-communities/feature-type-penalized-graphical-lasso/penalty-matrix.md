# The feature-type penalty matrix

For features `r` with genes `gene r` and types `type r`,
`Λ r c` is `λ_d` if `r = c`, `λ_s` if `r ≠ c` and `gene r = gene c`, and otherwise `λ_tt`, `λ_ti` or
`λ_ii` by whether `type r` and `type c` are both TE, one of each, or both IR (`Penalties.cross`).

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods, "Per-tissue Transcriptome-Wide Networks", Equation (2).
