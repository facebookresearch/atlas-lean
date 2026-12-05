# Subst At

Substitution at depth `c`: the variable `tvar c` becomes `A`, its dual `tvarDual c` becomes
`A.dual`, and the variables above `c` move down by one, as when the quantifier that binds
`tvar c` is removed. Under a quantifier the depth grows by one and `A` is lifted, so no variable
of `A` is captured.
