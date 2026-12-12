# The maximal ideal of a filtered colimit of local rings

Let $(R_j,\mathfrak m_j)$ be a diagram of commutative local rings on a small nonempty filtered category. Assume all transition homomorphisms are unital and local. Write $L$ for a colimit in commutative rings, $\iota_j:R_j\to L$ for its structure maps, and $\mathfrak m_L$ for its maximal ideal. As a subset of $L$,

$$
\mathfrak m_L=\bigcup_{j}\iota_j(\mathfrak m_j).
$$

Here $\iota_j(\mathfrak m_j)$ is the set of images of elements of the stage ideal, not the ideal it generates in $L$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (7.18), p. 47, and solution, p. 184, which identifies the ideal as a union of images.
- Mathlib: [CommRingCat.FilteredColimit.maximalIdeal_eq_iUnion_of_isColimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FilteredColimitsLocal.lean#L92 "CommRingCat.FilteredColimit.maximalIdeal_eq_iUnion_of_isColimit").
