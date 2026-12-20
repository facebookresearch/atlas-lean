# Small colimits of rings

Fix a universe $u$. The category of rings with carriers in $u$ and unital ring homomorphisms has all colimits indexed by categories with objects and arrows in $u$. Rings here need not commute. Each such diagram admits a cocone from which there is a unique compatible homomorphism to the vertex of any other cocone of rings. For the empty diagram, the colimit is the initial ring $\mathbb Z$: there is a unique unital homomorphism from $\mathbb Z$ to every ring. The zero ring is allowed as an object but is not initial.

## Idea

In the category of rings, the coproduct of $\mathbb Z[x]$ and $\mathbb Z[y]$ is the free associative ring $\mathbb Z\langle x,y\rangle$: the images of $x$ and $y$ in a target ring need not commute. In the category of commutative rings, the coproduct is instead $\mathbb Z[x,y]$. The universal property tests maps into a different class of targets.

## Statements

- [Small colimits of rings](statement.md) — `RingCat.Colimits.hasColimits_ringCat`.

## In Mathlib

- [Small colimits in the category of commutative rings, universal among cocones with commutative target — `CommRingCat.Colimits.hasColimits_commRingCat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/Colimits.lean#L584 "CommRingCat.Colimits.hasColimits_commRingCat")
