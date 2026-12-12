# Local Table

`localTable σ o e xs ys = max {G(u,v) | u infix of xs, v infix of ys}`, where
`G(u,v) = Gotoh.gotohTab σ o e u v` is the global affine-gap optimum. Both intervals may be
empty, so the maximum includes `G([],[]) = 0`. Each interval pair has its own global table.

## Sources

- O. Gotoh (1982), *An improved algorithm for matching biological sequences*.
- T. F. Smith and M. S. Waterman (1981), *Identification of common molecular subsequences*.
