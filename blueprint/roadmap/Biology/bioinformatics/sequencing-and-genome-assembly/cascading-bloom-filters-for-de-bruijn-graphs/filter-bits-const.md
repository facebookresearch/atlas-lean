# Terms of the memory series of a uniform cascade

When every filter has `r` bits per stored
element, the estimated bits per node of the filters are `r (c ^ r) ^ j` for `B₂ⱼ₊₁`, which stores
nodes, and `e r (c ^ r) ^ (j + 1)` for `B₂ⱼ₊₂`, which stores critical false positives: the series
`r + e r c ^ r + r c ^ r + e r c ^ (2 r) + ⋯`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Memory and time usage", Eq. (3). https://doi.org/10.1186/1748-7188-9-2
