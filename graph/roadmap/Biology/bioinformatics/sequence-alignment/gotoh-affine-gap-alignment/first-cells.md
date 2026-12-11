# First Cells

The row for an empty first strand contains one cell per suffix of the second, longest first.
`firstCells o e [] = [(0, 0, 0)]`. If `r = firstCells o e ys` and `Y` is the third component
of its first cell, then `firstCells o e (b :: ys) = allowStop (Y + o, Y + o, Y + e) :: r`:
consuming `b` opens a gap in the first strand or extends one already open there.
