# Inner anodyne maps are stable under pushout products with monomorphisms

If i:A→B is a monomorphism of simplicial sets and j:C→D is inner anodyne, then the map (B×C) amalgam_(A×C) (A×D)→B×D is inner anodyne.

## Proof sketch

The pinned native proof uses the parametrized internal-Hom adjunction to reduce lifting against an inner fibration to the inner-anodyne pairing for a union of products of simplices. That pairing supplies the required inner lifting and hence the pushout-product statement.

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean), SSet.innerAnodyneExtensions_pushoutObjObjι, lines98–108; complete proof with innerFibration_pullbackObjObjπ.
