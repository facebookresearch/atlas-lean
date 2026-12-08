# Typing of iterated packages

If `e` has the type `ExistsN.inst κs As T`, the body `T` with
the witness types `As` for its telescope `κs` of bound type variables, in the context `Γ`, then the
iterated package `ExistsN.pack κs T As e` has the iterated existential type `ExistsN.ty κs T` in
`Γ`.
