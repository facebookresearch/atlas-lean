# Critical false positives

For a finite set `T₀` of nodes and a map `nbhd` that sends a
node to its potential neighbours, the critical false positives are the potential neighbours of
nodes that the filter `B₁`, which stores `T₀`, accepts but that do not belong to `T₀`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter". https://doi.org/10.1186/1748-7188-9-2
