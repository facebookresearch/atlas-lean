# Noetherian approximation of finitely presented modules

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md). Assume that $S$ is essentially of finite
presentation over $R$, and let $M$ be a [finitely presented](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md) $S$-module. There exist a directed set
$(\Lambda, \leq)$ and a directed system of local homomorphisms $R_\lambda \to S_\lambda$ of local
rings together with $S_\lambda$-modules $M_\lambda$, with the following properties:

1. The colimit of the system $R_\lambda \to S_\lambda$ is $R \to S$. The colimit of the system
   $M_\lambda$ is $M$.
2. Each $R_\lambda$ is essentially of finite type over $\mathbf{Z}$.
3. Each $S_\lambda$ is essentially of finite type over $R_\lambda$.
4. Each $M_\lambda$ is finite over $S_\lambda$.
5. For each $\lambda \leq \mu$, the map

   $$
   S_\lambda \otimes_{R_\lambda} R_\mu \longrightarrow S_\mu
   $$

   presents $S_\mu$ as the [localization](../../../Algebra/modules/module-localization.md) of $S_\lambda \otimes_{R_\lambda} R_\mu$ at a prime ideal.
6. For each $\lambda \leq \mu$, the map

   $$
   M_\lambda \otimes_{S_\lambda} S_\mu \longrightarrow M_\mu
   $$

   is an isomorphism.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md), for local homomorphisms
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md), for localization at a prime ideal

## Proof depends on

- [Absolute Noetherian approximation of local ring maps](absolute-noetherian-approximation-of-local-ring-maps.md)

## Expansion

- Obtain the directed local approximation $R = \operatorname{colim} R_\lambda$, with each
  $R_\lambda$ essentially of finite type over $\mathbf{Z}$.
- Descend the finitely many polynomial equations presenting $S$ to a stage $\lambda_1$; form
  their images and the inverse-image primes $\mathfrak q_\lambda$ at later stages, and set

  $$
  S_\lambda =
  (R_\lambda[x_1, \ldots, x_n]/(f_{1,\lambda}, \ldots, f_{m,\lambda}))_{\mathfrak q_\lambda}.
  $$

- Choose a finite presentation $S^{\oplus s} \to S^{\oplus t} \to M \to 0$ and let
  $A \in \operatorname{Mat}(t \times s, S)$ be its presentation matrix.
- Descend $A$ to a matrix $A_{\lambda_2}$ over $S_{\lambda_2}$ at a stage
  $\lambda_2 \geq \lambda_1$.
- For each $\lambda \geq \lambda_2$, let $A_\lambda$ be the image of $A_{\lambda_2}$ and define

  $$
  M_\lambda = \operatorname{Coker}
  (S_\lambda^{\oplus s} \xrightarrow{A_\lambda} S_\lambda^{\oplus t}).
  $$

- Verify all six conclusions.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Section 10.127, Tag 00QX.
