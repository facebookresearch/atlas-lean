# Potential neighbours of a de Bruijn graph node

The potential neighbours of a word `u`
are its right and its left extensions: for a `k`-mer `u` with `k ≥ 1`, the `k`-mers that overlap
`u` by `k - 1` letters (`mem_rightExtensions_iff` and `mem_leftExtensions_iff`).

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Preliminaries". https://doi.org/10.1186/1748-7188-9-2
