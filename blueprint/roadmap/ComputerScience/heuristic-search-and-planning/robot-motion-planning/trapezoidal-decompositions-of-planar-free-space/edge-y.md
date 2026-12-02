# Edge Y

Y-coordinate of the line through edge `e` at x-coordinate `x`, via
`Cslib.Algorithms.Lean.Geometry.lineY` on the coordinate pairs. The
geometric reading needs `e.1 0 ≠ e.2 0`; for a vertical edge the formula
totalizes by division-by-zero and returns `e.1 1` at every `x`.
