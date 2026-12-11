# Tri Param

Parameters of a triangular law: top value `v > 0` and scale `r > 0`. The law (`triLaw`) has
CDF `p / (p + r)` on `[0, v)` and an atom of mass `r / (v + r)` at `v`, so the atom mass
`q = r / (v + r)` lies strictly between `0` and `1` and `r = v q / (1 - q)`. The point mass
(`q = 1`) is not a value of this type.
