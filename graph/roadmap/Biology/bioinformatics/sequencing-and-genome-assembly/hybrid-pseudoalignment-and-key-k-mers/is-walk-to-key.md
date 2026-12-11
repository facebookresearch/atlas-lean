# Forward walk to a key `k`-mer

A nonempty list `[v₀, …, vₘ]` of words is a forward walk
to a key `k`-mer in the de Bruijn graph of the colored database `D` when each `vⱼ → vⱼ₊₁` is an
edge, `v₀, …, vₘ₋₁` are not key `k`-mers and `vₘ` is one: the walk forward from `v₀` that stops
at the first key `k`-mer it reaches.

## Sources

- J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*, Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the paragraph after Lemma 1).
