# Ordered Jaccard index of two lists

For lists `u` and `v`,
`orderedJaccard u v = colinearMatchSize u v / |u.toFinset ∪ v.toFinset|` as a real number.
Lean's division by zero gives `orderedJaccard [] [] = 0`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (ordered Jaccard index `Ĵ`).
