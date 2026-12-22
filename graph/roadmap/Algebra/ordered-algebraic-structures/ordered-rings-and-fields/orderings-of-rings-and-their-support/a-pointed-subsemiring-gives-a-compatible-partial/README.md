# A pointed subsemiring gives a compatible partial order on a ring

Let $R$ be a ring and let $P\subseteq R$ be a subsemiring: it contains $0,1$ and is closed under addition and multiplication. Assume $P$ is pointed, meaning that $p$ and $-p$ can both belong to $P$ only if $p=0$. For the partial order $a\le b$ defined by $b-a\in P$, the ring is ordered: addition preserves order, $0\le1$, and multiplication on either side by a nonnegative element preserves order. Totality of the order and commutativity of multiplication are not required.

## Idea

If $b-a$ lies in the cone and $c$ is in the cone, both $c(b-a)$ and $(b-a)c$ do too. These are exactly the differences testing the two multiplication inequalities. Pointedness has a different job: it prevents distinct elements from being both above and below one another.

Source: Mathlib, [`IsOrderedRing.ofSubsemiring`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Cone.lean#L33 "IsOrderedRing.ofSubsemiring").

## Statements

- [A pointed subsemiring gives a compatible partial order on a ring](statement.md)
- [The nonnegative cone of an ordered ring is pointed](the-nonnegative-cone-of-an-ordered-ring-is-point.md) — This checks pointedness for the nonnegative cone of a ring that is already ordered.
