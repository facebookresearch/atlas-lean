# Nonzero rings have a nonzero filtered colimit

Let $J$ be a small category which is either empty or filtered. Consider a diagram of commutative rings with identity and unital homomorphisms on $J$, and let $L$ be any ring exhibiting its colimit. If $0\ne1$ at every stage, then $0\ne1$ in $L$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (7.9)(1), p. 44, and solution, p. 183, for the nonempty filtered case. The empty indexing category is permitted by the declaration.
- Mathlib: [CommRingCat.FilteredColimits.nontrivial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FilteredColimits.lean#L369 "CommRingCat.FilteredColimits.nontrivial").
