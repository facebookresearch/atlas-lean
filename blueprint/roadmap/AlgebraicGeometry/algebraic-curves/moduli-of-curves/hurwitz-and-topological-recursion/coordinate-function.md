# Coordinate function of a map to the projective line

`coordinateFunction f e z` is
`f (e.symm z)` read in `ℂ`, with `∞` sent to the junk value `0` via `OnePoint.elim 0 id`. Outside
`e.target` the value is junk. The value at a pole is discarded when computing meromorphic orders.
`OnePoint ℂ` represents the projective line, as in `OnePoint.equivProjectivization`.
