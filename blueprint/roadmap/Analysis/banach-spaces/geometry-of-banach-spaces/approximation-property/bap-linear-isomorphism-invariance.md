# BAP is invariant under Banach isomorphisms

If $E$ has $\lambda$-BAP and $S:E\to F$ is a Banach-space isomorphism, then $F$ has $\max\{1,\lambda\|S\|\|S^{-1}\|\}$-BAP. The maximum also covers the zero space.

## Proof sketch

Given a compact $K\subset F$, approximate on $S^{-1}(K)$ to within the requested error divided by $\|S\|$ when $F\ne0$. Conjugating the finite-rank approximant $T$ gives $STS^{-1}$ of norm at most $\lambda\|S\|\|S^{-1}\|$. For the zero space the zero operator suffices.

## Depends on

- [The lambda-bounded approximation property](lambda-bounded-approximation-property.md)
- [Banach-space isomorphisms](../metric-and-nonlinear-geometry/banach-mazur/banach-space-isomorphism.md)

## Sources

- Atlas-Lean repository library at frozen main0eacee4269d7ef118d45f0bce817555d7def6114 — [source edition](https://github.com/facebookresearch/atlas-lean/blob/0eacee4269d7ef118d45f0bce817555d7def6114/MathlibExt/Analysis/FunctionalAnalysis/ApproximationProperty.lean), HasApproximationProperty.of_continuousLinearEquiv; same conjugation construction.
- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Introduction BAP definition.
