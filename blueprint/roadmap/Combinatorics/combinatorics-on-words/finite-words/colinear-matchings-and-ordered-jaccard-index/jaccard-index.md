# Jaccard index of finite sets

For finite sets `A` and `B`,
`jaccardIndex A B = |A ∩ B| / |A ∪ B|` as a real number. Lean's division by zero gives
`jaccardIndex ∅ ∅ = 0`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (Jaccard index `J`).
