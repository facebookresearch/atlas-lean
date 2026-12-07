# Edges of the graph implied by string positions

For `k : ℕ` and a finite set `C` of
positions of strings, the `k`-mer walks `kmers k ((s.drop i).take (j + k - i))` of the substrings
from position `i` to the end of the `k`-mer at position `j` of a string `s`, for consecutive
positions `(s, i)` and `(s, j)` of `C`: `i < j`, and no `(s, l)` with `i < l < j` lies in `C`.

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 3 (an edge for every two consecutive junction positions, there for the junction positions only).
