# Mismatches move the bisulfite hash by at most twice as many bits

For `w ≤ m`, if `P`
has length `m` and `P'` differs from `P` in at most `k` positions, then `bsHash w P'` differs from
`bsHash w P` in at most `2 k` bits.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "A Hamming/bisulfite-aware de Bruijn hash function", after Definition 4. https://doi.org/10.1186/s12859-016-0910-3
