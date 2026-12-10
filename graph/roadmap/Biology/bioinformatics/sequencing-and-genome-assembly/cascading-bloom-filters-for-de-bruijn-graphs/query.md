# Querying a cascade truncated after `t` filters

`query H T₀ nbhd t u` asks `B₁, …, Bₜ`
in turn whether they accept `u`. If `Bᵢ₊₁` is the first filter that rejects `u`, the answer is
whether `i` is odd; if all `t` filters accept `u`, the answer is read from the explicitly stored
set `Tₜ`: whether `u ∈ Tₜ` holds exactly when `t` is even.

## Sources

- K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Cascading Bloom filter", Lemma 1 and the paragraphs after it. https://doi.org/10.1186/1748-7188-9-2
