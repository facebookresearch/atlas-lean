# The windows of the hash of a text

For a de Bruijn hash `h` with `0 < w` and a text
`T` of length at least `m`, the `w`-mers of `textHash m h T` are the fingerprints of the `m`-mers
of `T`, in order: `h(T)[i..i+w-1] = h(T[i..i+m-1])` for `0 ≤ i ≤ n - m`.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "The dB-hash data structure", Definition 2. https://doi.org/10.1186/s12859-016-0910-3
