# Subst Var

Substitution of a variable in a type: `Ty.substVar k y T` replaces index `k` by
variable `y` and lowers every index above `k` by one; `y` is lifted under binders. The
`All-E` conclusion `U_y` is `Ty.substVar 0 y U`: the bound variable becomes `y`.
