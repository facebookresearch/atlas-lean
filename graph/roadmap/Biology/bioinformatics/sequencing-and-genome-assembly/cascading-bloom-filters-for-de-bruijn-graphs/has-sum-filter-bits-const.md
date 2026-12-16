# Memory of a uniform cascade (Eq. (3))

Let every filter have `r > 0` bits per stored
element. Under the source's size estimates, with `e` non-node extensions per node, the infinite
cascade uses `(1 + e c ^ r) r / (1 - c ^ r)` bits per node: the sum of the series
`r + e r c ^ r + r c ^ r + e r c ^ (2 r) + ⋯`. The source takes `e = 6`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Memory and time usage", Eq. (3). https://doi.org/10.1186/1748-7188-9-2
