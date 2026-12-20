# Small colimits of rings

Fix a universe $u$. The category of rings with carriers in $u$ and unital ring homomorphisms has all colimits indexed by categories with objects and arrows in $u$. Rings here need not commute. Each such diagram admits a cocone from which there is a unique compatible homomorphism to the vertex of any other cocone of rings. For the empty diagram, the colimit is the initial ring $\mathbb Z$: there is a unique unital homomorphism from $\mathbb Z$ to every ring. The zero ring is allowed as an object but is not initial.

Source: Mathlib, [`RingCat.Colimits.hasColimits_ringCat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/Colimits.lean#L285 "RingCat.Colimits.hasColimits_ringCat").
