# A `k`-mismatch search only visits the radius-`2 k` ball

For `w ≤ m`, a word `P` of
length `m` and a word `P'` with at most `k` mismatches against `P`, the fingerprint `bsHash w P'`
lies in the radius-`2 k` Hamming ball around `bsHash w P`.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "A Hamming/bisulfite-aware de Bruijn hash function", after Definition 4. https://doi.org/10.1186/s12859-016-0910-3
