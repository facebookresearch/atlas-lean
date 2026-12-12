# The truncated cascade gives the in-neighbours of a node

Let `T₀` be a finite set of
`k`-mers with `k ≥ 1` and `v ∈ T₀`. For every `t`, a word `u` is an in-neighbour of `v` in the de
Bruijn graph of `T₀` if and only if `u` is a left extension of `v` and the cascade truncated after
`t` filters, built with the potential neighbours, answers yes for `u`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, sections "Preliminaries" and "Cascading Bloom filter". https://doi.org/10.1186/1748-7188-9-2
