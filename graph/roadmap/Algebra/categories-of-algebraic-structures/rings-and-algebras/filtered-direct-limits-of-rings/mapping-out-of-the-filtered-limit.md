# The universal property of the filtered-colimit ring

Take a small nonempty filtered diagram of commutative rings with identity and unital homomorphisms. Let $L$ be the ring of stage representatives, and let $\iota_j:R_j\to L$ send $x$ to the class of $(j,x)$. Given any commutative ring $T$ with identity and unital maps $h_j:R_j\to T$ compatible with every transition map, there is exactly one unital ring homomorphism $h:L\to T$ satisfying $h\circ\iota_j=h_j$ for every $j$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Theorem (7.7), p. 43, in particular the last paragraph of the proof for algebras over the integers.
- Mathlib: [CommRingCat.FilteredColimits.colimitCoconeIsColimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FilteredColimits.lean#L349 "CommRingCat.FilteredColimits.colimitCoconeIsColimit").
