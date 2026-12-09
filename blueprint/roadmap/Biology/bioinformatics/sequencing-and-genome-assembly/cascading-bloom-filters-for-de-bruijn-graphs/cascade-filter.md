# Filters of a cascading Bloom filter

`cascadeFilter H T₀ nbhd i` is the filter `Bᵢ₊₁`:
the Bloom filter with `H.bits i` bits and the hash functions `H.hashes i` that stores `Tᵢ`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter". https://doi.org/10.1186/1748-7188-9-2
