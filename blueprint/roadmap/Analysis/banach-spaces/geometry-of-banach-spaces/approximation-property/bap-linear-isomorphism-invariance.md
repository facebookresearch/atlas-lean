# BAP is invariant under Banach isomorphisms

If E has lambda-BAP and S:E→F is a Banach isomorphism, then F has $max(1,lambda ||S|| ||S^{-1}||)-BAP$. Compact sets and errors are transferred by $S^{-1}$ and S; the maximum also covers the zero space.

## Proof sketch

Conjugate each approximant by S and $S^{-1}$; the range remains finite dimensional and the norm estimate is multiplicative. The same compact-image argument proves AP invariance already present in the owned library.

## Depends on

- [The lambda-bounded approximation property](lambda-bounded-approximation-property.md)
- [Banach-space isomorphisms](../metric-and-nonlinear-geometry/banach-mazur/banach-space-isomorphism.md)

## Sources

- Atlas-Lean repository library at frozen main0eacee4269d7ef118d45f0bce817555d7def6114 — [source edition](https://github.com/facebookresearch/atlas-lean/blob/0eacee4269d7ef118d45f0bce817555d7def6114/MathlibExt/Analysis/FunctionalAnalysis/ApproximationProperty.lean), HasApproximationProperty.of_continuousLinearEquiv; same conjugation construction.
- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Introduction BAP definition.
