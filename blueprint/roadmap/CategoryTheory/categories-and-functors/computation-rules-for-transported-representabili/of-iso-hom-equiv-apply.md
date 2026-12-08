# Of Iso hom Equiv apply

For a representation `e : F.RepresentableBy Y`, an isomorphism `i : F ≅ G` and
`f : X ⟶ Y`, transport satisfies
`(e.ofIso i).homEquiv f = (i.app (Opposite.op X)).hom (e.homEquiv f)`.
The presheaf-value universe is independent of the category's morphism universe.
