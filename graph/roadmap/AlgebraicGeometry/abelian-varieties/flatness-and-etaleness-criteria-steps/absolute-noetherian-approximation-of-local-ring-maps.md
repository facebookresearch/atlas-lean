# Absolute Noetherian approximation of local ring maps

For a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) $R\to S$ between [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) that makes $S$ essentially of finite presentation over $R$, the map $R\to S$ is a directed colimit of local homomorphisms between local rings of finite type over $\mathbf Z$: some directed set $(\Lambda,\le)$ indexes local homomorphisms $R_\lambda\to S_\lambda$ of local rings, linked for $\lambda\le\mu$ by local transition maps $R_\lambda\to R_\mu$ and $S_\lambda\to S_\mu$, such that

1. taking colimits over $\Lambda$ gives back $R\to S$;
2. every $R_\lambda$ is essentially of finite type over $\mathbf Z$;
3. every $S_\lambda$ is essentially of finite type over $R_\lambda$;
4. whenever $\lambda\le\mu$, the natural map $S_\lambda\otimes_{R_\lambda}R_\mu\to S_\mu$ identifies $S_\mu$ with the [localization](../../../Algebra/modules/module-localization.md) of $S_\lambda\otimes_{R_\lambda}R_\mu$ at one of its [prime ideals](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md).

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

None.

## Expansion

- Prove that properties (1)–(4) above hold (The Stacks project authors, 2026, Tag 00QV).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Section 10.127, Tag 00QV.
