# Constraint Instance

An instance over the constants `Fin m` and the variables `Fin n`: a word equation
whose sides are words over `Fin m ⊕ Fin n`, an optional length constraint on the
lengths of the `n` variables, and an optional family of regular constraints that gives
one listed NFA over `Fin m` for every variable. `none` omits a kind of constraint;
`some` supplies its complete finite syntax.
