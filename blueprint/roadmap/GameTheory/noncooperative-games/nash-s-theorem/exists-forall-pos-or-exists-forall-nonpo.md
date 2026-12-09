# Sign alternative for a finite matrix

**Sign alternative for a finite matrix**, from von Neumann's minimax theorem. For a real
matrix `M` with finitely many, and at least one, rows and columns, either some mixture `q` of the
rows makes every column total `∑ x, q.weights x * M x y` strictly positive, or some mixture `p` of
the columns makes every row total `∑ y, p.weights y * M x y` nonpositive. The proof reindexes
along `Fintype.equivFin` and takes the row (respectively column) strategy of a saddle point when
the value is positive (respectively nonpositive).
