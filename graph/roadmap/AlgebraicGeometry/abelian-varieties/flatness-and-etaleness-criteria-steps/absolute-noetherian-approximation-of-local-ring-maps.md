# Absolute Noetherian approximation of local ring maps

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md), and assume that $S$ is essentially of finite
presentation over $R$. There exist a directed set $(\Lambda, \leq)$ and a [directed system](../../../RingTheory/ideals-and-constructions/finitely-presented-algebras-over-a-direct-limit/is-direct-limit.md) of local
homomorphisms $R_\lambda \to S_\lambda$ of local rings, indexed by $\lambda \in \Lambda$, whose
transition maps $R_\lambda \to R_\mu$ and $S_\lambda \to S_\mu$ for $\lambda \leq \mu$ are local
homomorphisms, with the following properties:

1. The colimit of the system $R_\lambda \to S_\lambda$ is $R \to S$.
2. Each $R_\lambda$ is essentially of finite type over $\mathbf{Z}$.
3. Each $S_\lambda$ is essentially of finite type over $R_\lambda$.
4. For each $\lambda \leq \mu$, the map from the [tensor product](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

   $$
   S_\lambda \otimes_{R_\lambda} R_\mu \longrightarrow S_\mu
   $$

   presents $S_\mu$ as the [localization](../../../Algebra/modules/module-localization.md) of $S_\lambda \otimes_{R_\lambda} R_\mu$ at a [prime ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md).

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Direct limit of a directed system](../../../RingTheory/ideals-and-constructions/finitely-presented-algebras-over-a-direct-limit/is-direct-limit.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Expansion

- Define a directed set (Stacks, Tag 00D3).
- Define ring maps essentially of finite type and essentially of finite presentation (Stacks, Tag 00QM).
- Prove that properties (1)–(4) above hold (Stacks, Tag 00QV).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Section 10.127, Tag 00QV.
