# Hash functions of a cascade of Bloom filters

For every `i : ℕ`, the filter `Bᵢ₊₁` of a
cascade has `bits i` bits and the list `hashes i` of hash functions `α → {0, …, bits i - 1}`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter". https://doi.org/10.1186/1748-7188-9-2
