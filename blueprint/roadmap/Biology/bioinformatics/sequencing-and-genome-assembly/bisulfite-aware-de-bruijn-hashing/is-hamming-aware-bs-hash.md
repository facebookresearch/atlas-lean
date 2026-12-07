# The bisulfite hash is Hamming-aware

For `0 < w ≤ m`, `bsHash w` is Hamming-aware on
words of length `m` with the bitwise XOR `List.zipWith xor` as operation and `|Z(k)| ≤ 3^k w^k`;
each `Z(k)` is made of XORs of at most `k` patterns of one or two bits, one for each mismatch.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "A Hamming/bisulfite-aware de Bruijn hash function", after Definition 4. https://doi.org/10.1186/s12859-016-0910-3
