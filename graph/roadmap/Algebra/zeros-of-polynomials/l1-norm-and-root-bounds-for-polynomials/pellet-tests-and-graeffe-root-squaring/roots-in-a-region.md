# The root multiset in a region of the complex plane

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. For any $U\subseteq\mathbb C$, define $Z_F(U)$ by retaining from the root multiset of $F$ every occurrence whose value belongs to $U$. Thus a root in $U$ contributes its full multiplicity, while a root outside $U$ contributes nothing. In particular $Z_F(\varnothing)$ is the empty multiset.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The multiset of polynomial roots in the coefficient domain](../../polynomial-root-multiset.md)
- Restrict a multiset by the membership predicate $z\in U$ (`Multiset.filter`).

## Proof depends on

None; this is a definition.

## Sources

- Ruben Becker, Michael Sagraloff, Vikram Sharma and Chee Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://cs.nyu.edu/~exact/doc/nearopt-roots-JSC18.pdf), author copy listed by the [NYU Exact Geometric Computation group](https://cs.nyu.edu/~exact/papers/) for *Journal of Symbolic Computation* **86** (2018), 51–96. Author PDF: equation (1) and the indexing of roots with repetitions, p. 4; §2, notation for roots in a region, p. 11; Corollary 1, p. 13, for counts with multiplicity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Multiset.filter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Multiset/Filter.lean#L43-L44 "Multiset.filter"), [`Multiset.count_filter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Multiset/Filter.lean#L315-L319 "Multiset.count_filter").
