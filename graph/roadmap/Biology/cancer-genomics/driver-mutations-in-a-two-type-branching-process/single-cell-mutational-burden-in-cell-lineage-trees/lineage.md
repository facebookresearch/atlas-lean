# Cell lineages of the discrete-time Yule process

For a choice history `a` of the first
`i` steps, `lineage i a k` is the list of division labels on the path from the progenitor to
cell `k : Fin (i + 1)`, most recent first. The progenitor has the empty lineage,
`lineage 0 a = fun _ => []`, and
`lineage (i + 1) a = divide (lineage i (Fin.init a)) i (a (Fin.last i))`.

## Sources

- C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results, subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process” and Fig 1b (preprint arXiv:2309.06355v3, Model, Figure 1b).
