# Unit-reflecting transition maps give unit-reflecting structure maps

Let $L$ be a colimit of a small nonempty filtered diagram of commutative rings with identity and unital maps. Suppose every transition reflects units: an element of its source is a unit whenever its image is a unit. For every stage $j$, the structure homomorphism $R_j\to L$ also reflects units. The stage rings themselves are not assumed local.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (7.18), p. 47, and solution, p. 184, for local maps between local rings. The declaration only requires the transition maps to reflect units.
- Mathlib: [CommRingCat.FilteredColimit.isLocalHom_ι](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FilteredColimitsLocal.lean#L57 "CommRingCat.FilteredColimit.isLocalHom_ι").
