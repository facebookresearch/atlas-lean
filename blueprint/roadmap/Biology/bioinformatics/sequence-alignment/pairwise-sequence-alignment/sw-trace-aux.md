# Local traceback from a cell

The local traceback from cell `(i, j)` of the table `T` with
fuel `n`, where `acc` holds the columns already emitted. It stops at a cell of the top row or the
left column, at an interior cell equal to `0`, when the fuel is `0` (even at a nonzero interior
cell), and when a letter it needs is missing (`i > |xs|` or `j > |ys|`); it then returns that
cell's position and `acc`. Otherwise it steps as in `nwTraceAux`, and each move makes a bounded
number of operations: scorer calls, additions and comparisons of scores, indexed accesses and one
cons onto `acc`.
`swTraceback` starts at a cell `(i, j)` of the table with fuel `i + j`. Each move consumes one unit
of fuel and decreases `i + j` by one on an up or left move and by two on a diagonal. Thus
`i + j ≤ remaining fuel` is preserved, so only the border or a cell equal to `0` stops it.
