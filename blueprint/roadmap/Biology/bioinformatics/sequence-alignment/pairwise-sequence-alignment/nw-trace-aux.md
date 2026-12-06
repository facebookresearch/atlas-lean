# Global traceback from a cell

The global traceback from cell `(i, j)` of the table `T` with
fuel `n`, where `acc` holds the columns already emitted. A cell of the top row steps left and one
of the left column steps up; an interior cell steps diagonally if `T[i-1][j-1] + σ` gives the
cell, else up if `T[i-1][j] + gap` does, else left. It returns `acc` unchanged at cell `(0, 0)`,
when the fuel is `0` (at any cell), and when a letter it needs is missing (`i > |xs|` or
`j > |ys|`). `nwTraceback` starts at `(|xs|, |ys|)` with fuel `|xs| + |ys|`. Each move consumes
one unit of fuel and decreases `i + j` by one on an up or left move and by two on a diagonal. Thus
`i + j ≤ remaining fuel` is preserved, so it stops only at `(0, 0)`. The table and the sequences
are arrays, so each move makes a bounded number of operations: scorer calls, additions and
comparisons of scores, indexed accesses and one cons onto `acc`.
