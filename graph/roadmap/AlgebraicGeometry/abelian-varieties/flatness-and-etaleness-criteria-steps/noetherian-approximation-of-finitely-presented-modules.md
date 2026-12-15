# Noetherian approximation of finitely presented modules

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md). Assume that $S$ is essentially of finite
presentation over $R$, and let $M$ be a [finitely presented](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md) $S$-[module](../../../Algebra/modules/module.md). There exist a directed set
$(\Lambda, \leq)$ and a [directed system](../../../RingTheory/ideals-and-constructions/finitely-presented-algebras-over-a-direct-limit/is-direct-limit.md) of local homomorphisms $R_\lambda \to S_\lambda$ of local
rings together with $S_\lambda$-modules $M_\lambda$, with the following properties:

1. The colimit of the system $R_\lambda \to S_\lambda$ is $R \to S$. The colimit of the system
   $M_\lambda$ is $M$.
2. Each $R_\lambda$ is essentially of finite type over $\mathbf{Z}$.
3. Each $S_\lambda$ is essentially of finite type over $R_\lambda$.
4. Each $M_\lambda$ is finite over $S_\lambda$.
5. For each $\lambda \leq \mu$, the map from the [tensor product](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

   $$
   S_\lambda \otimes_{R_\lambda} R_\mu \longrightarrow S_\mu
   $$

   presents $S_\mu$ as the [localization](../../../Algebra/modules/module-localization.md) of $S_\lambda \otimes_{R_\lambda} R_\mu$ at a [prime ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md).
6. For each $\lambda \leq \mu$, the map

   $$
   M_\lambda \otimes_{S_\lambda} S_\mu \longrightarrow M_\mu
   $$

   is an isomorphism.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Direct limit of a directed system](../../../RingTheory/ideals-and-constructions/finitely-presented-algebras-over-a-direct-limit/is-direct-limit.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Absolute Noetherian approximation of local ring maps](absolute-noetherian-approximation-of-local-ring-maps.md)

## Expansion

- Define a directed set (Stacks, Tag 00D3).
- Define ring maps essentially of finite type and essentially of finite presentation (Stacks, Tag 00QM).
- Prove that properties (1)–(6) above hold (Stacks, Tag 00QX).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Section 10.127, Tag 00QX.
