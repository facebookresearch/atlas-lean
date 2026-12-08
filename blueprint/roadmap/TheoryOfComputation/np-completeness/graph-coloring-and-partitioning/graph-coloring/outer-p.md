# Outer P

Every record alone and against every later record. It accepts once the first and third
lists run out together, whatever is left of the second and fourth: `outerP n K [] [0] [] []` is
`true`. On paired projections, with `us.length = vs.length` and `as.length = bs.length` as the
verifier passes them, it accepts only when all four lists run out together.
