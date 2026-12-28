# Semistandard Young tableaux

A semistandard tableau of a Young diagram is an array of natural numbers indexed by pairs $(i,j)$, where row $i$ counts downwards and column $j$ counts rightwards, both starting at zero. Inside the diagram, entries increase weakly along each row and strictly down each column. Zero is allowed as a cell label. Outside the diagram every entry must be zero.

## Idea

Filling each cell with its row index gives a tableau: each row is constant and each column increases downwards. In particular, every cell of row zero gets label zero, so a zero entry does not tell you whether its position is outside the diagram.

## Statements

- [Weak rows and strict columns](weak-rows-and-strict-columns.md) (`SemistandardYoungTableau`)
