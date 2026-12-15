# Descent of flatness to a Noetherian approximation stage

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) and let $M$ be an $S$-[module](../../../Algebra/modules/module.md). Let
$(\Lambda, \leq)$, the local ring homomorphisms $R_\lambda \to S_\lambda$, and the
$S_\lambda$-modules $M_\lambda$ be the data of a system as in
[Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md). Assume that $M$ is flat over $R$.
Then there exists $\lambda \in \Lambda$ such that $M_\lambda$ is flat over $R_\lambda$.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Expansion

- Define a flat module (Stacks, Tag 00HB).
- Define the Tor groups of modules over a ring (Stacks, Section 00LY).
- Prove that $\operatorname{Tor}_1^R(M,R/I)$ is the kernel of the map from the [tensor product](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) $I\otimes_R M$ to $M$ for every ideal $I$ of a ring $R$ and every $R$-module $M$ (Stacks, Tag 00M6).
- Prove that for a commutative square of local homomorphisms of local Noetherian rings $R\to S$, $R'\to S'$, $R\to R'$, $S\to S'$, a proper ideal $I\subset R$ and a finite $S$-module $M$, with $I'=IR'$ and $M'=M\otimes_S S'$, if $S'$ is a localization of $S\otimes_R R'$, $M/IM$ is flat over $R/I$ and $\operatorname{Tor}_1^R(M,R/I)\to\operatorname{Tor}_1^{R'}(M',R'/I')$ is zero, then $M'$ is flat over $R'$ (Stacks, Tag 00MO).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.3 (Tag 00R6).
