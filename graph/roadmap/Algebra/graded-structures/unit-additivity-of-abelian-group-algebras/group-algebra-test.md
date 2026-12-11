# When an abelian group algebra is unit-additive

Let $A$ be a **nonzero commutative ring with identity** and $G$ an **abelian group**. In the group algebra $A[G]$, elements are finite sums of basis terms $a[g]$ and the basis multiplication is $[g][h]=[gh]$. Then $A[G]$ is unit-additive if and only if $A$ is unit-additive and one of the following holds:

- $A$ has characteristic zero and $G$ is the trivial group.
- $A$ has characteristic $p^e$, for a prime $p$ and $e\ge1$, and every $g\in G$ has order a power of $p$.

In the second case the identity has order $1=p^0$. The power of $p$ bounding the order of an individual element need not work for other elements; no bound on all the orders, and no finiteness of $G$, is assumed.

## Depends on

- [Unit-additive rings](unit-additive.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Group rings](../../../GroupTheory/group-rings/README.md), for group-ring notation.
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Undergraduate ring theory: a reading guide](../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the characteristic of a ring with identity.

## Proof depends on

- [Unit-additivity descends to the identity component](identity-component.md)
- [Positive characteristic of a unit-additive ring](possible-characteristics.md)
- [A prime-order obstruction in the group algebra](prime-order-obstruction.md)
- [Nilpotent basis differences after reduction to characteristic p](p-power-differences.md)
- [Unit-additivity is unchanged modulo a nil ideal](nil-quotient.md)

## Expansion

Use the full criterion of Theorem 3.6, not just the prime-order obstruction. In characteristic zero a group with no nonidentity invertible elements must be trivial. In characteristic $p^e$ the relevant quotient is by the subgroup of elements of $p$-power order: since this quotient is a group, positivity means it is trivial. For sufficiency the proof passes through the nil quotient modulo $p$ and then kills the basis differences.

## Related results

- [Monoid algebras as graded direct sums](https://github.com/facebookresearch/atlas-lean/blob/5bc947b5211863f265b7b36d80889d52f3c2c83e/graph/roadmap/Algebra/graded-structures/monoid-algebras-as-graded-direct-sums/README.md)

## Sources

- N. Epstein and J. Shapiro, [*Rings where a non-nilpotent sum of units is a unit*](https://arxiv.org/pdf/2307.11036v6), Journal of Algebra 672 (2025), 120–144; arXiv:2307.11036v6, Corollary 3.7, p. 11; Theorem 3.6 and proof, p. 10, and Definition 3.1, p. 8, for the group specialization and the elementwise torsion convention.
