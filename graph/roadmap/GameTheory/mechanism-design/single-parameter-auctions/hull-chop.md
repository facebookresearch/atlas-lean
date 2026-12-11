# Hull Chop

Set `H(q) = interceptHull r c (min q a) - d`. At `q`, `hullChop r a c d` is the minimum of
`H(q)` and `H(a) * (1 - q) / (1 - a)`, with division by zero interpreted as zero.
