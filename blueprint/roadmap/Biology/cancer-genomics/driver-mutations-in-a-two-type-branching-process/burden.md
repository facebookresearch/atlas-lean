# Mutational burden of a lineage

For mutation counts `u : ℕ × Fin 2 → ℕ`, where `u (j, b)`
is the number of new mutations of daughter `b` of the division at step `j`, the burden of a
lineage `l` is the sum `(l.map u).sum` of `u` over the labels of `l`.

## Sources

- C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results, subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process” and Fig 1b (preprint arXiv:2309.06355v3, Model, Figure 1b).
