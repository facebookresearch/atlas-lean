# Additive functors transport the given homotopy equivalence

For preadditive categories V and W, an additive functor F:V→W, any complex shape c and a specified homotopy equivalence e:C≈D of homological complexes, the native functor map gives F(C)≈F(D). Its forward and inverse maps are F(e.hom) and F(e.inv), and its homotopies are the images of the specified homotopies.

## Proof sketch

Reuse the exact native CategoryTheory.Functor.mapHomotopyEquiv. Apply the additive functor to every homotopy component. Additivity preserves the sums in dH+Hd; functoriality preserves the compositions and identity. This is documentation/reuse of the existing all-shapes native construction, not another Lean declaration or a coefficient-only interface clone.

## Sources

- mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean), CategoryTheory.Functor.mapHomotopy and mapHomotopyEquiv.
