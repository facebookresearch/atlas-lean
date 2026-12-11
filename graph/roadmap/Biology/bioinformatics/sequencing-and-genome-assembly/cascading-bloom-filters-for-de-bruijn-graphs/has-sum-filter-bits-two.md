# Memory of a cascade with a different first filter (Eq. (4))

Let `B₁` have `a` bits per
stored element and every later filter `b > 0`. Under the source's size estimates, with `e`
non-node extensions per node, the infinite cascade uses
`a + b (e c ^ a + c ^ b) / (1 - c ^ b)` bits per node: the sum of the series
`a + e b c ^ a + b c ^ b + e b c ^ (a + b) + ⋯`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Using different values of r for different filters", Eq. (4). https://doi.org/10.1186/1748-7188-9-2
