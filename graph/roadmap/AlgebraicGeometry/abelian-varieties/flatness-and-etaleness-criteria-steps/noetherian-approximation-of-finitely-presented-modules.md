# Noetherian approximation of finitely presented modules

Let $R\to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) between [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) making $S$ essentially of finite presentation over $R$, and let $M$ be an $S$-[module](../../../Algebra/modules/module.md) of [finite presentation](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md). Then the data $(R\to S,M)$ is a directed colimit of data of finite type: some directed set $(\Lambda,\le)$ indexes local homomorphisms $R_\lambda\to S_\lambda$ of local rings and $S_\lambda$-modules $M_\lambda$, forming a directed system, such that

1. taking colimits over $\Lambda$ gives back $R\to S$ and $M$;
2. every $R_\lambda$ is essentially of finite type over $\mathbf Z$;
3. every $S_\lambda$ is essentially of finite type over $R_\lambda$;
4. every $M_\lambda$ is a finite $S_\lambda$-module;
5. whenever $\lambda\le\mu$, the natural map $S_\lambda\otimes_{R_\lambda}R_\mu\to S_\mu$ identifies $S_\mu$ with the [localization](../../../Algebra/modules/module-localization.md) of $S_\lambda\otimes_{R_\lambda}R_\mu$ at one of its [prime ideals](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md);
6. whenever $\lambda\le\mu$, the natural map $M_\lambda\otimes_{S_\lambda}S_\mu\to M_\mu$ is bijective.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Absolute Noetherian approximation of local ring maps](absolute-noetherian-approximation-of-local-ring-maps.md)

## Expansion

- Prove that properties (1)–(6) above hold (The Stacks project authors, 2026, Tag 00QX).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Section 10.127, Tag 00QX.
