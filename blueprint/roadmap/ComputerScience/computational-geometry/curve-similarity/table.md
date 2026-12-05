# Table

The row-major bottleneck table for `height` rows and `width` columns. Each entry stores a
value and the direction of a predecessor. Each cell uses only entries already appended, with
first-coordinate predecessors preferred on ties. This definition does not run the recursive
`recurrence` at each cell.
