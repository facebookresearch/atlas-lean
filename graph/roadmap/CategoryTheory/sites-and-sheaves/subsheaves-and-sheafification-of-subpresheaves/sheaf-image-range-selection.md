# Sheaf Image Range Selection

On an arbitrary site, for `p i : U i ⟶ X` between sheaves valued in
`Type s`, a selection consists of a type `Index : Type s`, a map
`select : Index → I`, and a map `index : I → Index` such that every `p i`
and `p (select (index i))` have equal image subobjects of `X`. The selected
family retains the original domains, and `I` has no size bound.
