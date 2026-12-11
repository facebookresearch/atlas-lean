# A filtered module over a filtered semiring

Let $R$ be a semiring with identity, not necessarily commutative. Let $I$ be an additive monoid with a partial order, and let $S$ be a preordered collection of subsets of $R$. Fix a ring filtration $F,L:I\to S$. Let $M$ be a left $R$-module whose addition makes it a commutative monoid. Let $J$ be a partially ordered set with a specified operation $I\times J\to J$, written $(i,j)\mapsto i\mathbin{+_{v}}j$, and let $T$ be a preordered collection of subsets of $M$.

A pair $G,H:J\to T$ is a module filtration over $F$ when $G$ is monotone, $H(j)$ is a least upper bound of the $G(k)$ for $k<j$, and scalar multiplication respects the two indices:

$$r\in F(i),\quad m\in G(j)\quad\Longrightarrow\quad r\,m\in G(i\mathbin{+_{v}}j).$$

The module indices need not be the ring indices. No finiteness or exhaustiveness hypothesis is included.

## Sources

- C. Schnell, [*Algebraic D-modules*](https://www.math.stonybrook.edu/~cschnell/pdf/notes/d-modules.pdf), Stony Brook 2019 course notes (PDF dated 25 August 2019), Lecture 2, Definition 2.11, p. 8, for the scalar compatibility of a left Weyl-algebra module with the order or Bernstein filtration. Schnell uses an exhaustive sequence of linear subspaces, with the levels finitely generated over the degree-zero algebra. This is not a source for the general semiring or the two different index sets.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsModuleFiltration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FilteredAlgebra/Basic.lean#L95 "IsModuleFiltration").
