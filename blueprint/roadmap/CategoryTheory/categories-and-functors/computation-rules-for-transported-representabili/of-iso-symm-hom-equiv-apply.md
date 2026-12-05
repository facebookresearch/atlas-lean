# Of Iso symm hom Equiv apply

For `e : F.RepresentableBy Y`, `i : G ≅ F` and `f : X ⟶ Y`, inverse transport satisfies
`(e.ofIso i.symm).homEquiv f = (i.app (Opposite.op X)).toEquiv.symm (e.homEquiv f)`.
This uses the same selected representation and an independent presheaf-value universe.
