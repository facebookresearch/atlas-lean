# Sets of a cascading Bloom filter

`cascadeSet H T₀ nbhd i` is the set `Tᵢ`: `T₀` is the
set of nodes, `T₁` is the set of critical false positives, and for `i ≥ 0` the set `Tᵢ₊₂` consists
of the elements of `Tᵢ` that the filter `Bᵢ₊₂`, which stores `Tᵢ₊₁`, accepts.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter". https://doi.org/10.1186/1748-7188-9-2
