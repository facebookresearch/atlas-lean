# Unit-additivity is unchanged modulo a nil ideal

Let $I$ be an ideal in a commutative ring $R$ with identity. Suppose each element of $I$ is nilpotent, that is, $I\subseteq\sqrt{(0)}$. Then $R$ is unit-additive if and only if $R/I$ is unit-additive. No power of $I$ as a whole is required to vanish.

## Depends on

- [Unit-additive rings](unit-additive.md)
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/quotient-ring.md)
- [Reading route: core graduate commutative algebra](../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §1, for the nilradical as the ideal of nilpotent elements.

## Proof depends on

- [Unit-additive rings](unit-additive.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/quotient-ring.md)
- [Reading route: core graduate commutative algebra](../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §1, for the nilradical as the ideal of nilpotent elements.

## Expansion

Apply the two tests of Lemma 2.17: an element of $R$ is a unit, respectively nilpotent, precisely when its class modulo $I$ is. Lift two units in the forward direction and test the image of their sum in the reverse direction.

## Sources

- N. Epstein and J. Shapiro, [*Rings where a non-nilpotent sum of units is a unit*](https://arxiv.org/pdf/2307.11036v6), Journal of Algebra 672 (2025), 120–144; arXiv:2307.11036v6, Proposition 2.18, p. 7; Lemma 2.17 immediately before it tests units and nilpotents in the quotient.
