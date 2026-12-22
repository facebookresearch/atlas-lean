# Grade Product

Multiplication on associated graded quotient layers.

Postcompose filtered stage multiplication with the output quotient projection, then use
`LinearMap.liftQ₂` to descend both inputs by their preceding stages. The lower-left and
lower-right filtration laws give the two kernel conditions, including when a degree is zero.
