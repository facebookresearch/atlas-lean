# Descent of flatness to a Noetherian approximation stage

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) such that $S$ is essentially of finite presentation over $R$, and let $M$ be a [finitely presented](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md) $S$-[module](../../../Algebra/modules/module.md). Let $(\Lambda, \leq)$ be a directed set and let $R_\lambda \to S_\lambda$ ($\lambda \in \Lambda$) be a directed system of local homomorphisms of local rings, together with $S_\lambda$-modules $M_\lambda$, such that $R \to S$ is the colimit of the system $R_\lambda \to S_\lambda$ and $M$ is the colimit of the $M_\lambda$; each $R_\lambda$ is essentially of finite type over $\mathbf Z$; each $S_\lambda$ is essentially of finite type over $R_\lambda$; each $M_\lambda$ is finite over $S_\lambda$; and for $\lambda \le \mu$ the map $S_\lambda \otimes_{R_\lambda} R_\mu \to S_\mu$ presents $S_\mu$ as the [localization](../../../Algebra/modules/module-localization.md) of $S_\lambda \otimes_{R_\lambda} R_\mu$ at a [prime ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md) and the map $M_\lambda \otimes_{S_\lambda} S_\mu \to M_\mu$ is an isomorphism (The Stacks project, Algebra, Lemma 10.128.3, Tag 00R6). Assume that $M$ is flat over $R$.
Then there exists $\lambda \in \Lambda$ such that $M_\lambda$ is flat over $R_\lambda$.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)

## Expansion

- Define a flat module (Stacks, Tag 00HB).
- Define the tensor product of modules over a ring (Stacks, Section 00CV).
- Define the Tor groups of modules over a ring (Stacks, Section 00LY).
- Prove that $\operatorname{Tor}_1^R(M,R/I)$ is the kernel of the map $I\otimes_R M\to M$ for every [ideal](../../../RingTheory/commutative-rings/ideal.md) $I$ of a ring $R$ and every $R$-module $M$ (Stacks, Tag 00M6).
- Prove that for a commutative square of local homomorphisms of local [Noetherian rings](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) $R\to S$, $R'\to S'$, $R\to R'$, $S\to S'$, a proper ideal $I\subset R$ and a finite $S$-module $M$, with $I'=IR'$ and $M'=M\otimes_S S'$, if $S'$ is a localization of $S\otimes_R R'$, $M/IM$ is flat over $R/I$ and $\operatorname{Tor}_1^R(M,R/I)\to\operatorname{Tor}_1^{R'}(M',R'/I')$ is zero, then $M'$ is flat over $R'$ (Stacks, Tag 00MO).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.3 (Tag 00R6).
