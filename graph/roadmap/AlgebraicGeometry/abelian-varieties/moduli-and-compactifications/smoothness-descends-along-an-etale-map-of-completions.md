# Smoothness descends along an étale map of completions

Here a Noetherian ring is *excellent* if it is universally catenary, the formal fibres of its local rings are geometrically regular, and every [finitely generated algebra](../../../RingTheory/algebras-and-differentials/finitely-generated-algebra.md) over it has an open regular locus. Let $A$ be an excellent [Noetherian](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) [normal domain](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md), and let $I \subset A$ be an [ideal](../../../RingTheory/commutative-rings/ideal.md) with $\sqrt I = I$ such that $A$ is complete for the $I$-adic topology; put $S = \operatorname{Spec} A$ and $S_0 = \operatorname{Spec}(A/I)$. Let $X_1$ and $X_2$ be schemes locally of finite type over $S$, with $X_2$ proper over $S$, let $\pi \colon \mathfrak X_1 \to \mathfrak X_2$ be an [étale](../../schemes-and-morphisms/etale-morphism-of-schemes.md) surjective morphism of their $I$-adic completions, and let $B_1 \subset X_1$ and $B_2 \subset X_2$ be reduced closed subschemes with $I$-adic completions $\mathfrak B_1$ and $\mathfrak B_2$. If $X_1 \setminus B_1$ is [smooth](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) over $S$ of relative dimension $r$ and $\mathfrak B_1 \subset \pi^{-1}(\mathfrak B_2)$ as formal subschemes, then $X_2 \setminus B_2$ is smooth over $S$ of relative dimension $r$.

## Depends on

- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Normal domain](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md)
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideal.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Finitely generated algebra](../../../RingTheory/algebras-and-differentials/finitely-generated-algebra.md)

## Proof depends on

None.

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: Proposition 4.1.
- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)): More on Algebra, Tag 07QT, for the definition of an excellent ring; copy read: `more-algebra.tex` at that commit, SHA-256 0106554339e8966fe04411b2ae9f9cd856b165849feef0c7bc37634819064708.
