# A linear scan computes the colinear k-mer matching of paralogs

Let `a` be an ancestral
sequence and `e₁`, `e₂` mutation histories of its two copies `s₁ = applyAll e₁ a` and
`s₂ = applyAll e₂ a`. Suppose that the `k`-mer lists `kmers k s₁` and `kmers k s₂` have no
repeated entry and that every shared `k`-mer is an unmutated copy of one ancestral `k`-mer in
both copies (`SharedKmersUnmutated k a e₁ e₂`). Then the two-pointer scan of the two `k`-mer
lists returns `s₁ ⊛ s₂`, and it takes at most `s₁.length + s₂.length + 2` steps.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (computing `s ⊛ s'` in linear time by a simple scan, after Lemma 1).
