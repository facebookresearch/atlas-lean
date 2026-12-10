# The ring of stage representatives in a filtered colimit

Let $J$ be a small nonempty filtered category: two objects map to a common object, and each parallel pair of arrows becomes equal after postcomposition with some arrow. Let $R_j$ be a diagram of commutative rings with identity and unital homomorphisms indexed by $J$. The filtered-colimit ring is built from pairs $(j,x)$ with $x\in R_j$. Identify $(i,x)$ with $(j,y)$ when there are arrows $i\to k$ and $j\to k$ under which $x$ and $y$ have the same image in $R_k$.

On the resulting classes, add or multiply two representatives by mapping them to a common stage and performing the operation there. Negation is taken within a stage; the zero and unit are represented by the zero and unit of any stage.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, §(7.1), p. 42, and Theorem (7.7) with its construction and proof, p. 43, in the case of commutative algebras over the integers.
- Mathlib: [CommRingCat.FilteredColimits.colimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FilteredColimits.lean#L335 "CommRingCat.FilteredColimits.colimit").
