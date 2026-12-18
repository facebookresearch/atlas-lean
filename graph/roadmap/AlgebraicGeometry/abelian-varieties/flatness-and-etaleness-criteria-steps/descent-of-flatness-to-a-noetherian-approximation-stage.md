# Descent of flatness to a Noetherian approximation stage

Take $R\to S$, $M$ and a system $(\Lambda,\ R_\lambda\to S_\lambda,\ M_\lambda)$ with properties (1)–(6) of [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md). If $M$ is flat over $R$, then some stage is already flat: $M_\lambda$ is flat over $R_\lambda$ for at least one $\lambda\in\Lambda$.

## Depends on

- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)

## Proof depends on

- [Ideal of a ring](../../../RingTheory/commutative-rings/ideal.md)
- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Expansion

- Prove that $\operatorname{Tor}^R_i(M,N)$ does not depend, up to canonical isomorphism, on the chosen free resolution of $M$ (The Stacks project authors, 2026, Section 00LY).
- Prove that $\operatorname{Tor}_1^R(M,R/I)$ is the kernel of the map $I\otimes_R M\to M$ for every [ideal](../../../RingTheory/commutative-rings/ideal.md) $I$ of a ring $R$ and every $R$-module $M$ (The Stacks project authors, 2026, Tag 00M6).
- Prove that for a commutative square of local homomorphisms of local [Noetherian rings](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) $R\to S$, $R'\to S'$, $R\to R'$, $S\to S'$, a proper ideal $I\subset R$ and a finite $S$-module $M$, with $I'=IR'$ and $M'=M\otimes_S S'$, if $S'$ is a [localization](../../../Algebra/modules/module-localization.md) of $S\otimes_R R'$, $M/IM$ is flat over $R/I$ and $\operatorname{Tor}_1^R(M,R/I)\to\operatorname{Tor}_1^{R'}(M',R'/I')$ is zero, then $M'$ is flat over $R'$ (The Stacks project authors, 2026, Tag 00MO).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.3 (Tag 00R6).
