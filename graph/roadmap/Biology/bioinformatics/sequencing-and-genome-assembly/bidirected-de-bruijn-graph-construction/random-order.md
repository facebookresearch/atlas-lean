# Order on `t`-mers from a permutation

Let `e : (Fin t → α) ≃ Fin (σ ^ t)` be the
enumeration `Fintype.equivFin`. For a permutation `π` of the `t`-mers, `randomOrder π` sends a
`t`-mer `x` to the real number `e (π x)`. A uniformly random `π` among the `(σ ^ t)!`
permutations gives the uniformly random order of the random minimizer.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (random orders) and Theorem 2 (random minimizer). https://doi.org/10.1186/s13015-025-00270-0
