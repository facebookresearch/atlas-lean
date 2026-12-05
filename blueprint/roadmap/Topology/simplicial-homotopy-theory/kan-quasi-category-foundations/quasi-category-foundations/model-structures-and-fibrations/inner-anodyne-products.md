# Products with a simplicial set preserve inner anodyne extensions

For simplicial sets X,Y,Z in a universe u and an inner anodyne map f:X→Y, the product map f×id_Z:X×Z→Y×Z is inner anodyne.

## Proof sketch

Use the inner-anodyne pushout-product theorem with the monomorphism from the initial simplicial set to Z. Its pushout-product is the displayed product map.

## Sources

- Mathlib, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean), SSet.innerAnodyneExtensions.whiskerRight, lines128–132, actual proof via the initial-map pushout-product; full compiled signature independently checked.
