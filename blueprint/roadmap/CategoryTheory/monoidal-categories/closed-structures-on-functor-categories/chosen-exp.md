# Chosen Exp

For a chosen monoidal tensor on presheaves valued in
`Type (max (max w u) v)`, the presheaf `chosenExp F G` sends a test object `Q`
to `(F ⊗ uliftYoneda.obj Q.unop ⟶ G)`. Restriction is precomposition with
`F ◁ uliftYoneda.map f.unop`. This definition does not require `Closed F`.
