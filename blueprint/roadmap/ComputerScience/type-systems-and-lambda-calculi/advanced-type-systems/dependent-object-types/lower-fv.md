# Lower Fv

Free variables through a binder: drop `0` (the bound variable) and decrement every
other index. Used by `Ty.fv` under `Ty.all`.
