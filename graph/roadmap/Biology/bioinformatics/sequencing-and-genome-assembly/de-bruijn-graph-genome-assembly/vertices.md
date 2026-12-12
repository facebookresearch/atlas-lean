# Vertices of the de Bruijn graph of complete genomes

For a finite set `S` of strings and
`k : ℕ`, the vertices of the de Bruijn graph `G(S, k)`: the `k`-mers of the strings of `S`
(`kmers k s`, the windows `(s.drop i).take k` with `i + k ≤ |s|`).

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 2.
