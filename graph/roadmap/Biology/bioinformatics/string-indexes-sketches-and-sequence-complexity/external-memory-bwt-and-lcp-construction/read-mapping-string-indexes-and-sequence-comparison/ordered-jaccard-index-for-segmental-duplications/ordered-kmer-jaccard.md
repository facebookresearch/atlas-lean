# Ordered k-mer Jaccard index

For strings `s` and `s'`,
`orderedKmerJaccard k s s' = orderedKmerMatch k s s' / |kmerSet k s ∪ kmerSet k s'|`, that is
`Ĵ(s, s') = (s ⊛ s') / |K(s) ∪ K(s')|`, as a real number. Lean's division by zero gives `0` when
both `k`-mer sets are empty.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (ordered Jaccard index `Ĵ`).
