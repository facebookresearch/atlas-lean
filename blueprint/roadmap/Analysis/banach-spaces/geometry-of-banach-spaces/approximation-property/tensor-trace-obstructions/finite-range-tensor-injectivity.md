# Finite-range tensors are detected by their operators

If E is Banach and F⊂E is finite dimensional, the map $Phi_{E,F}:E*$ completed-projective-tensor F→L(E,F) is injective.

## Proof sketch

Choose a finite basis of F and its bounded coordinates. Applying these coordinates to the tensor gives bounded functionals g_i on E, and finite-dimensional expansion gives u=sum_i g_i tensor e_i. The coordinates of $Phi_{E,F}(u)(x)$ are g_i(x). Thus $Phi_{E,F}(u)=0$ forces every g_i=0 and u=0. No injectivity of the completed tensor inclusion into E* completed-projective-tensor E is assumed.

## Depends on

- [The operator associated to a projective tensor](tensor-associated-operator.md)
- [Auerbach's theorem](../../auerbach-bases/exists-auerbach-basis.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica147 (1981),89–108 — [source edition](https://doi.org/10.1007/BF02392870), Rank-one operator test, printed p91.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/FiniteDimension.lean), bounded finite-dimensional coordinate maps.
