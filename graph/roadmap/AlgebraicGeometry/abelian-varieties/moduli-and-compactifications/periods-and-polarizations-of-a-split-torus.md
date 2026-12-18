# Periods and polarizations of a split torus

Here a Noetherian ring is *excellent* if it is universally catenary, the formal fibres of its local rings are geometrically regular, and every [finitely generated algebra](../../../RingTheory/algebras-and-differentials/finitely-generated-algebra.md) over it has an open regular locus. Let $A$ be an excellent [Noetherian](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) [normal domain](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md) with fraction field $K$, and let $I \subset A$ be an [ideal](../../../RingTheory/commutative-rings/ideal.md) with $\sqrt I = I$ such that $A$ is complete for the $I$-adic topology; put $S = \operatorname{Spec} A$ and $S_0 = \operatorname{Spec}(A/I)$. Let $\tilde G = \operatorname{Spec} A[\mathcal X^\alpha : \alpha \in X]/(\mathcal X^\alpha \mathcal X^\beta - \mathcal X^{\alpha+\beta},\ \mathcal X^0 - 1)$ be the split torus over $S$ with character group $X$, a free [abelian group](../../../GroupTheory/group-basics/abelian-group.md) of rank $r$, whose characters are the elements $\mathcal X^\alpha$ of its coordinate ring, so that every character $\mathcal X^\alpha$ takes a value $\mathcal X^\alpha(y) \in K^*$ at each $y \in \tilde G(K) \cong (K^*)^r$. A *set of periods* is a [subgroup](../../../GroupTheory/group-basics/subgroup.md) $Y \subset \tilde G(K)$ isomorphic to $\mathbb Z^r$. A *polarization* of $Y$ is a homomorphism $\phi \colon Y \to X$ such that $\mathcal X^{\phi(y)}(z) = \mathcal X^{\phi(z)}(y)$ for all $y, z \in Y$ and $\mathcal X^{\phi(y)}(y) \in I$ for every $y \in Y \setminus \{0\}$.

## Depends on

- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Normal domain](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md)
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideal.md)
- [Finitely generated algebra](../../../RingTheory/algebras-and-differentials/finitely-generated-algebra.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

None.

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: the introduction, Section 1, Definitions 1.1 and 1.2.
- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)): More on Algebra, Tag 07QT, for the definition of an excellent ring; copy read: `more-algebra.tex` at that commit, SHA-256 0106554339e8966fe04411b2ae9f9cd856b165849feef0c7bc37634819064708.
