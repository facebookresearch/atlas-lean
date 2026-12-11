# Correctness of the cascading Bloom filter (Lemma 1)

Let `u` be a node or a potential
neighbour of a node, and let `Bᵢ₊₁` be the first filter of the cascade that rejects `u`: the
filters `B₁, …, Bᵢ` accept `u` and `Bᵢ₊₁` rejects it (`i = 0` when `B₁` rejects `u`). Then `u` is
a node if and only if `i` is odd.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter", Lemma 1. https://doi.org/10.1186/1748-7188-9-2
