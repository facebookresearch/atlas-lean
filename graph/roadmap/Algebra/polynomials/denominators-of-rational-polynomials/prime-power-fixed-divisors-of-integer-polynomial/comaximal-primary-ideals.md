# Primary ideals with distinct maximal radicals are comaximal

Let $R$ be a commutative Noetherian ring with identity. Let $Q_1$ and $Q_2$ be primary ideals of $R$ whose radicals $M_1=\sqrt{Q_1}$ and $M_2=\sqrt{Q_2}$ are distinct maximal ideals. Then $Q_1$ and $Q_2$ are comaximal:

$$Q_1+Q_2=R.$$

## Depends on

- [Primary ideals and their specified radicals](../../../../RingTheory/noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof

If $Q_1+Q_2$ were proper, the ascending chain condition would give a maximal ideal $N$ containing it. The quotient $R/N$ is a field, so $N$ is prime. For each $i\in\{1,2\}$, every element of $\sqrt{Q_i}$ has a positive power in $Q_i\subseteq N$, and therefore belongs to $N$. Thus $M_1\subseteq N$ and $M_2\subseteq N$. Maximality forces $M_1=N=M_2$, contrary to their distinctness.

## Proof depends on

- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)

## Sources

- Giulio Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/html/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242, §3, paragraph on coprime ideals immediately following the minimality discussion of equation (4).
