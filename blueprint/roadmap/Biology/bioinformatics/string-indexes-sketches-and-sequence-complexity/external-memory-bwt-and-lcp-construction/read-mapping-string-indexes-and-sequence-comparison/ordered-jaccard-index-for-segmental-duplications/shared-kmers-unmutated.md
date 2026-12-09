# Shared k-mers are unmutated ancestral copies

For an ancestral sequence `a` and mutation
histories `e₁` and `e₂` of its two copies `s₁ = applyAll e₁ a` and `s₂ = applyAll e₂ a`, every
`k`-mer `w ∈ kmerSet k s₁ ∩ kmerSet k s₂` occurs at a position `i` of `s₁` and a position `j` of
`s₂` that descend from one position `p` of `a` carrying `w`:
`(kmers k s₁)[i]? = some w`, `(kmers k s₂)[j]? = some w`, `(kmers k a)[p]? = some w`, and
`trace e₁ (p + t) = some (i + t)` and `trace e₂ (p + t) = some (j + t)` for every `t < k`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection", Lemma 1 (shared `k`-mers were shared before any mutation).
