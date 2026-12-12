# Typing of iterated unpacking

If `e` has the iterated existential type `ExistsN.ty κs T`
in the context `Γ`, and `body` has the type `R` weakened past the telescope `κs` of new type
variables, in the context `Γ` weakened past that telescope and extended by a term variable of type
`T`, then `ExistsN.unpack κs T R e body` has the type `R` in `Γ`.
