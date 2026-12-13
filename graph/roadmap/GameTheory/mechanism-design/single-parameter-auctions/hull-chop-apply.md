# Hull Chop apply

For any curve `r` and reals `a, c, d, q`, `hullChop r a c d q` equals `min (interceptHull r
c (min q a) - d) ((interceptHull r c a - d) * (1 - q) / (1 - a))`.
