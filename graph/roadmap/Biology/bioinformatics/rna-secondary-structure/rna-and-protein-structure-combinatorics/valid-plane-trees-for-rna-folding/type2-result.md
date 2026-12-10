# Replacement of a type 2 local move

`type2Result S i j i' j'` replaces the pairs
`(i, j')` and `(j, i')` of `S` by `(i, j)` and `(i', j')`: it is
`insert (i, j) (insert (i', j') ((S.erase (i, j')).erase (j, i')))`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Definition 2.2.
