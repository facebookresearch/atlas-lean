# The maximum colinear k-mer matching of paralogs counts their shared k-mers

Let `a` be
an ancestral sequence and `e₁`, `e₂` mutation histories of its two copies
`s₁ = applyAll e₁ a` and `s₂ = applyAll e₂ a`. Suppose that the `k`-mer lists `kmers k s₁` and
`kmers k s₂` have no repeated entry and that every shared `k`-mer is an unmutated copy of one
ancestral `k`-mer in both copies (`SharedKmersUnmutated k a e₁ e₂`). Then
`s₁ ⊛ s₂ = |K(s₁) ∩ K(s₂)|`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection", proof of Lemma 1.
