# Pattern matching through hashes

Let `h` be a de Bruijn hash with `0 < w`. If a word
`P` of length `m` matches a text `T` at offset `i`, then `h P` matches `textHash m h T` at
offset `i`.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "The dB-hash data structure", Lemma 1. https://doi.org/10.1186/s12859-016-0910-3
