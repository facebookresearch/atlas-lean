# The bisulfite hash is invariant under bisulfite conversions

If `P'` is obtained from
`P` by changing some C (`1`) to T (`3`) and some G (`2`) to A (`0`), then `P` and `P'` have the
same bisulfite hash, so one index serves both converted strands.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "A Hamming/bisulfite-aware de Bruijn hash function". https://doi.org/10.1186/s12859-016-0910-3
