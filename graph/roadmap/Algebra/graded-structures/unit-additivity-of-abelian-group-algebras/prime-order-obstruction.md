# A prime-order obstruction in the group algebra

Let $A$ be a nonzero unit-additive commutative ring with identity, $G$ an abelian group, and suppose $A[G]$ is unit-additive. In characteristic zero, $G$ has no element of prime order. If $A$ has characteristic $p^e$ with $p$ prime and $e\ge1$, $G$ has no element of prime order $q\ne p$.

In the proof, for a group element $t$ of order $q$ with $q$ invertible in the coefficient ring, the element used is

$$q^{-1}\sum_{j=0}^{q-1}[t^j].$$

Here $[g]$ denotes the basis element of the group algebra indexed by $g$. The displayed element is a nontrivial idempotent, whereas the finite-sum test forces it to be a unit or nilpotent. This obstruction by itself does not exclude elements of infinite order.

## Depends on

- [Unit-additive rings](unit-additive.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Group rings](../../../GroupTheory/group-rings/README.md), for group-ring notation.
- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Undergraduate ring theory: a reading guide](../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the characteristic of a ring with identity.

## Proof depends on

- [Testing unit-additivity by adding one or by finite sums](testing-sums.md)
- [Unit-additivity is unchanged modulo a nil ideal](nil-quotient.md)

## Expansion

Check the idempotent using the cyclic subgroup of order $q$, the inverse of $q$ and the distinct group-basis coordinates. Contrast it with an idempotent that is a unit or nilpotent, which must be one or zero, respectively. In characteristic zero the finite-sum condition on $A$ makes the nonnilpotent integer $q$ a unit.

## Sources

- N. Epstein and J. Shapiro, [*Rings where a non-nilpotent sum of units is a unit*](https://arxiv.org/pdf/2307.11036v6), Journal of Algebra 672 (2025), 120–144; arXiv:2307.11036v6, Theorem 3.6, necessity argument on p. 10, specialized to an abelian group; in positive characteristic the proof first reduces modulo $p$.
