# Correctness of the truncated cascade

Let `u` be a node or a potential neighbour of a
node. For every `t`, the cascade truncated after `t` filters, which stores `Tₜ` explicitly,
answers the query for `u` correctly: `query H T₀ nbhd t u` is true if and only if `u ∈ T₀`.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter", Lemma 1 and the paragraphs after it. https://doi.org/10.1186/1748-7188-9-2
