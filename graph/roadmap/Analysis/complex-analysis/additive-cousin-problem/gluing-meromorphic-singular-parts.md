# Gluing meromorphic functions modulo local holomorphic corrections

Suppose the additive Cousin problem is solvable on the open set $U\subseteq\mathbb C^n$. On each member $U_i$ of an open cover let $g_i$ be meromorphic, in the sense of locally being a quotient of holomorphic germs with nonzero denominator germ. Suppose every meromorphic difference $g_i-g_j$ extends holomorphically across its singularities on $U_i\cap U_j$. Then there is a meromorphic $g$ on $U$ such that $g-g_i$ is holomorphic on $U_i$ for every $i$.

## Depends on

- [Additive Cousin data and their solutions](additive-difference-data.md)
- [Holomorphic Germs At](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Identity theorem for holomorphic maps](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): on each component of an overlap the extended differences satisfy antisymmetry, and on each component of a triple overlap they sum to zero: these identities hold on the open set where the local denominators do not vanish, hence everywhere. By the assumed solvability choose $a_i-a_j=h_{ij}$. Then the local meromorphic functions $g_i-a_i$ agree on overlaps and define $g$, with $g-g_i=-a_i$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.6, Proposition 4.6.2 and the construction preceding it, p. 152.
