# The hash of a text is well defined

For a de Bruijn hash `h` with `0 < w` and a text
`T` of length `n ≥ m`, there is exactly one bit string of length `n - m + w` whose `w`-mers are
the fingerprints of the `m`-mers of `T`; `textHash m h T` is that string.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "The dB-hash data structure", Definition 2. https://doi.org/10.1186/s12859-016-0910-3
