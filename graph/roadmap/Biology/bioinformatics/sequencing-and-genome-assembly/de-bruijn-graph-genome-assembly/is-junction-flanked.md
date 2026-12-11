# Junction-flanked substring of complete genomes

For a finite set `S` of strings and
`k : ℕ`, a string `t` is junction-flanked when it is a substring (a contiguous infix) of a string
of `S` with at least `k + 1` letters, its first and its last `k`-mer are junctions of the de Bruijn
graph `G(S, k)` (`IsJunction`), and its other `k`-mers are not.

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 3 (the set `T` of Observation 1, defined there for one string and with no bound on the length; the bound of at least `k + 1` letters is added here).
