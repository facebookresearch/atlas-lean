# Absolute Noetherian approximation of local ring maps

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md), and assume that $S$ is essentially of finite
presentation over $R$. There exist a directed set $(\Lambda, \leq)$ and a directed system of local
homomorphisms $R_\lambda \to S_\lambda$ of local rings, indexed by $\lambda \in \Lambda$, whose
transition maps $R_\lambda \to R_\mu$ and $S_\lambda \to S_\mu$ for $\lambda \leq \mu$ are local
homomorphisms, with the following properties:

1. The colimit of the system $R_\lambda \to S_\lambda$ is $R \to S$.
2. Each $R_\lambda$ is essentially of finite type over $\mathbf{Z}$.
3. Each $S_\lambda$ is essentially of finite type over $R_\lambda$.
4. For each $\lambda \leq \mu$, the map

   $$
   S_\lambda \otimes_{R_\lambda} R_\mu \longrightarrow S_\mu
   $$

   presents $S_\mu$ as the [localization](../../../Algebra/modules/module-localization.md) of $S_\lambda \otimes_{R_\lambda} R_\mu$ at a prime ideal.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md), for local homomorphisms
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md), for localization at a prime ideal

## Proof depends on

- The localized polynomial presentation, local approximation of $R$, descent of defining
  equations, and inverse-image primes in the proof of The Stacks project, Algebra,
  Section 10.127, Tag 00QV

## Expansion

Expand the steps of the proof of The Stacks project, Algebra, Section 10.127, Tag 00QV:

- State the existence of a presentation $(R[x_1, \ldots, x_n]/I)_{\mathfrak q} \cong S$, with $I$
  finitely generated and $\mathfrak q$ a prime ideal of $R[x_1, \ldots, x_n]/I$.
- State the existence of the directed local approximation $R = \operatorname{colim} R_\lambda$,
  with each $R_\lambda$ essentially of finite type over $\mathbf{Z}$, used in the source proof.
- Descend the finitely many generators of $I$ to a stage and form their images at later stages.
- Form the inverse-image primes $\mathfrak q_\lambda$ and the corresponding localizations
  $S_\lambda$.
- Verify all four conclusions; the source leaves this verification to the reader.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Section 10.127, Tag 00QV.
