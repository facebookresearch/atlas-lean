# Choice histories of the discrete-time Yule process

`ChoiceHistory i` is the type of
tuples `a` with `a j : Fin (j + 1)` for every `j : Fin i`; the entry `a j` is the index of the
cell that divides at step `j`, when the population has `j + 1` cells.

## Sources

- C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results, subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process” (preprint arXiv:2309.06355v3, Model).
