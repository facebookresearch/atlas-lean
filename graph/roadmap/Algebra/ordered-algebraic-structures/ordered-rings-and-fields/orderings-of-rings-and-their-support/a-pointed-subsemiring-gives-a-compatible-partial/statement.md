# A pointed subsemiring gives a compatible partial order on a ring

Let $R$ be a ring and let $P\subseteq R$ be a subsemiring: it contains $0,1$ and is closed under addition and multiplication. Assume $P$ is pointed, meaning that $p$ and $-p$ can both belong to $P$ only if $p=0$. For the partial order $a\le b$ defined by $b-a\in P$, the ring is ordered: addition preserves order, $0\le1$, and multiplication on either side by a nonnegative element preserves order. Totality of the order and commutativity of multiplication are not required.

Source: Mathlib, [`IsOrderedRing.ofSubsemiring`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Cone.lean#L33 "IsOrderedRing.ofSubsemiring").
