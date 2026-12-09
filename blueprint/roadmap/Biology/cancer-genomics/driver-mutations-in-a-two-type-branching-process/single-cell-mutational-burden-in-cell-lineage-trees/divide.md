# One division step

For cell lineages `L : Fin (n + 1) → List (ℕ × Fin 2)`, a step `j`
and a cell `x : Fin (n + 1)`, `divide L j x : Fin (n + 2) → List (ℕ × Fin 2)` gives cell `x` the
lineage `(j, 0) :: L x`, gives every other cell `k : Fin (n + 1)` the lineage `L k`, and gives
the new last cell `Fin.last (n + 1)` the lineage `(j, 1) :: L x`.

## Sources

- C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results, subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process” (preprint arXiv:2309.06355v3, Model).
