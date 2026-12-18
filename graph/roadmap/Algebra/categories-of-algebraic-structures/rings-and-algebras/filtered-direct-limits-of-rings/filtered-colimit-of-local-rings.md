# A filtered colimit of local rings along local maps is local

Let $(R_j)$ be a diagram of commutative local rings indexed by a small nonempty filtered category. Suppose its unital transition homomorphisms are local, in the sense that they reflect units. If $L$ is a colimit of this diagram in commutative rings with identity, then $L$ is a local ring.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (7.18), p. 47, and its solution, p. 184, for locality of the colimit.
- Mathlib: [CommRingCat.FilteredColimit.isLocalRing_of_isColimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FilteredColimitsLocal.lean#L79 "CommRingCat.FilteredColimit.isLocalRing_of_isColimit").
