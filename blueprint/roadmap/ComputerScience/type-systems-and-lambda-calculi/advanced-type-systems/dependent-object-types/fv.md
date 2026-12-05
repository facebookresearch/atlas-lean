# Fv

Free variables of a type, as a list of de Bruijn indices: every index occurring in
`path` outside the binders above it, with bound variables removed and the rest
decremented (`lowerFv`). Used by the `Let` side condition `0 ∉ Ty.fv U`.
