# Querying a truncated cascade from a given filter

`queryFrom H T₀ nbhd u i n` asks the
filters `Bᵢ₊₁, …, Bᵢ₊ₙ` in turn whether they accept `u`. If `Bⱼ₊₁` is the first of them that
rejects `u`, the answer is whether `j` is odd; if all of them accept `u`, the answer is whether
`u ∈ Tᵢ₊ₙ` holds exactly when `i + n` is even.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter", Lemma 1 and the paragraphs after it. https://doi.org/10.1186/1748-7188-9-2
