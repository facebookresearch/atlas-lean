# Typing of packages

If `e` has the type `T.instantiate A`, the body `T` with the witness
type `A` for its bound type variable, in the context `Γ`, then the package `Exists.pack κ T A e`
has the existential type `Exists.ty κ T` in `Γ`.
