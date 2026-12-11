# Replacement of a type 1 local move

`type1Result S i j i' j'` replaces the pairs
`(i, j)` and `(i', j')` of `S` by `(i, j')` and `(j, i')`: it is
`insert (i, j') (insert (j, i') ((S.erase (i, j)).erase (i', j')))`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Definition 2.2.
