# Junction positions of complete genomes

For a finite set `S` of strings and `k : ℕ`, the
set `J(S, k)` of positions `(s, i)` with `s ∈ S` and `i + k ≤ |s|` whose `k`-mer
`(kmers k s)[i] = (s.drop i).take k` is a junction of the de Bruijn graph `G(S, k)`
(`IsJunction`).

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 2.
