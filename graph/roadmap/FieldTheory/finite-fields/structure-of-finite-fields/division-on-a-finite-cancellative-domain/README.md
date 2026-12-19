# Division on a finite cancellative domain

Let $R$ be a finite ring with decidable equality and $0\ne1$, in which multiplication by any nonzero element cancels on both sides. The construction equips the same carrier, with its given addition, multiplication, zero and one, with a division-ring structure. Inversion sends zero to zero; for a nonzero element $a$ it selects the inverse by solving the multiplication equation with right-hand side $1$ using the finite carrier. Commutativity is not assumed.

## Idea

A nonzero element acts injectively by multiplication. Because the carrier is finite, the value one is attained, allowing an inverse to be chosen without assuming commutativity. See the [pinned construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralDomain.lean#L98 "Fintype.divisionRingOfIsDomain"). Compare the [commutative finite-domain result](../../finite-integral-domain-field.md); the construction here need not assume commutativity.

## Statements

- [The division-ring structure induced by cancellation and finiteness](the-division-ring-structure-induced-by-cancellat.md) — `Fintype.divisionRingOfIsDomain`.
