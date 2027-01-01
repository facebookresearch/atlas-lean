# Finite Power Combination coefficients mul

Let `R` be a semiring with a `ℚ`-algebra structure and `e : Fin N → R`. Put `F(x)=∑ i : Fin N,
x^i.val • e i`. If `F(a)*F(b)=F(a*b)` for all natural `a,b < N` coerced to `ℚ`, then for every
`i,j : Fin N`, `e i * e j = if i=j then e i else 0`. The condition for all natural `a,b` is a
special case.
