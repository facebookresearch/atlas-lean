# Field orders and their nonnegative cones

Let $K$ be a field. A field order is a total order $\le$ on $K$ such that $a\le b$ implies $a+c\le b+c$ for every $c\in K$, and $ac\le bc$ whenever $0\le c$.

The map sending an order to its nonnegative cone $\{x\in K:0\le x\}$ is a bijection from field orders on $K$ to subsets $P\subseteq K$ satisfying all four conditions

$$
P+P\subseteq P,\qquad PP\subseteq P,\qquad
P\cup(-P)=K,\qquad P\cap(-P)=\{0\}.
$$

Here $P+P$ and $PP$ consist of the sums and products of pairs of elements of $P$, respectively, and $-P=\{-x:x\in P\}$. The inverse sends $P$ to the order given by

$$
a\le_P b\quad\Longleftrightarrow\quad b-a\in P.
$$

No order on $K$ is assumed in advance.

## Depends on

- [Field](../field.md)
- [Partially ordered set](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Power set of a subset of a fixed set](../../../SetTheory/sets-functions-relations/power-set.md)

## Proof depends on

- Additive inverses, distributivity and the order axioms for a partial order in which every pair is comparable.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1 (2022), Definition 1.1.4, p. 2, Notation 1.1.18 and Proposition 1.1.19(a)–(c) with proof, pp. 6–7.
- Mathlib: [Subsemiring.IsPointed.nonneg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Cone.lean#L25 "Subsemiring.IsPointed.nonneg") and [Subsemiring.IsSpanning.nonneg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Cone.lean#L28 "Subsemiring.IsSpanning.nonneg") for the two sign conditions on a nonnegative cone. [IsOrderedRing.ofSubsemiring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Cone.lean#L33 "IsOrderedRing.ofSubsemiring") supplies order compatibility for the partial order from a pointed subsemiring.
