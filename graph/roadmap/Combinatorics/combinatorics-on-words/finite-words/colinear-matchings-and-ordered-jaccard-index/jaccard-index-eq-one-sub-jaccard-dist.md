# Jaccard index and lattice Jaccard distance

For finite sets `A` and `B`, the Jaccard index
is one minus the lattice Jaccard distance of the cardinality valuation:
`jaccardIndex A B = 1 - JaccardLattice.jaccardDist (fun X => (X.card : ℝ)) A B`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Putative SD detection" (Jaccard index `J`).
