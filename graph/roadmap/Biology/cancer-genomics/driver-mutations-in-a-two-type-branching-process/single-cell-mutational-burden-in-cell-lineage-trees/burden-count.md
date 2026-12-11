# Mutational burden distribution

For mutation counts `u : ℕ × Fin 2 → ℕ` and cell
lineages `L : Fin (n + 1) → List (ℕ × Fin 2)`, `burdenCount u L k` is the number of cells `m`
with `burden u (L m) = k`.

## Sources

- C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results, subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process” (`B_{k,i}`; preprint arXiv:2309.06355v3, Model).
