# Typing of unpacking

If `e` has the existential type `Exists.ty κ T` in the context `Γ`,
and `body` has the type `R` weakened past the new type variable of kind `κ`, in the context `Γ`
weakened past that type variable and extended by a term variable of type `T`, then
`Exists.unpack κ T R e body` has the type `R` in `Γ`.
