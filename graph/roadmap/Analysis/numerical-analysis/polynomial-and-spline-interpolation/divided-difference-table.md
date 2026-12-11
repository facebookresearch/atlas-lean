# Divided Difference Table

The cell at start `i` and order `k` is the last divided difference of the nodes
at indices `i` through `i + k`, inclusive. The bound `i + k < n` restricts the table
to valid cells for `n` nodes.
