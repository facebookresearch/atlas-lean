# The truncated cascade gives the out-neighbours of a node

Let `T₀` be a finite set of
`k`-mers with `k ≥ 1` and `u ∈ T₀`. For every `t`, a word `v` is an out-neighbour of `u` in the
de Bruijn graph of `T₀` if and only if `v` is a right extension of `u` and the cascade truncated
after `t` filters, built with the potential neighbours, answers yes for `v`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, sections "Preliminaries" and "Cascading Bloom filter". https://doi.org/10.1186/1748-7188-9-2
