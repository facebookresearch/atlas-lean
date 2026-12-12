# Unit-additivity descends to the identity component

Let a commutative monoid $M$ with identity $1_M$ grade a commutative ring with identity: its additive group decomposes as $R=\bigoplus_{a\in M}R_a$ and $R_aR_b\subseteq R_{ab}$. If $R$ is unit-additive, its subring $R_{1_M}$ is unit-additive. In particular, for the natural grading of a group algebra $A[G]$ of an abelian group over a commutative coefficient ring, this component is the copy of $A$ supported at the identity of $G$.

## Depends on

- [Unit-additive rings](unit-additive.md)
- [Subring containing the identity](../../rings-and-fields/subring-with-identity.md)
- [Sum support proj eq](../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/projections-in-internally-graded-algebras/sum-support-proj-eq.md), for the additive decomposition into homogeneous components.

## Proof depends on

- [Unit-additive rings](unit-additive.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Expansion

For the descent implication of Epstein–Shapiro, Proposition 3.2 (p. 8), the needed component rule is that multiplication by an identity-degree element preserves each degree; multiplicativity of the projection is not needed.

## Related results

- [Monoid algebras as graded direct sums](https://github.com/facebookresearch/atlas-lean/blob/5bc947b5211863f265b7b36d80889d52f3c2c83e/graph/roadmap/Algebra/graded-structures/monoid-algebras-as-graded-direct-sums/README.md)
- [The natural component is the image of a coefficient insertion](https://github.com/facebookresearch/atlas-lean/blob/5bc947b5211863f265b7b36d80889d52f3c2c83e/graph/roadmap/Algebra/graded-structures/monoid-algebras-as-graded-direct-sums/natural-component-at-one-exponent.md)
- [Additive projection onto a homogeneous component](https://github.com/facebookresearch/atlas-lean/blob/dd4aacdd89c3b2b7af097ad50994e9a4038fcf97/graph/roadmap/Algebra/graded-structures/homogeneous-products-and-degree-zero-projection/projecting-to-one-degree.md)
- [Homogeneous products and degree-zero projection](https://github.com/facebookresearch/atlas-lean/blob/dd4aacdd89c3b2b7af097ad50994e9a4038fcf97/graph/roadmap/Algebra/graded-structures/homogeneous-products-and-degree-zero-projection/README.md)

## Sources

- N. Epstein and J. Shapiro, [*Rings where a non-nilpotent sum of units is a unit*](https://arxiv.org/pdf/2307.11036v6), Journal of Algebra 672 (2025), 120–144; arXiv:2307.11036v6, Proposition 3.2, descent implication and proof, p. 8; the natural monoid-algebra grading on p. 9 and its application to the coefficient ring in the proof of Theorem 3.6, p. 10.
