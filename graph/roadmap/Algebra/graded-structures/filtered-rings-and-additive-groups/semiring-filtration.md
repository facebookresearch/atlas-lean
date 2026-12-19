# A semiring filtration compatible with the unit and multiplication

Let $R$ be a semiring with identity, not necessarily commutative. Let $I$ be an additive monoid with a partial order, and let $S$ be a preordered collection of subsets of $R$. Two families $F,L:I\to S$ specify a ring filtration if:

- $F$ is monotone and $L(j)$ is a least upper bound of all $F(i)$ with $i<j$;
- $1_R\in F(0)$;
- $x\in F(i)$ and $y\in F(j)$ imply $xy\in F(i+j)$.

The order comparison uses the preorder on $S$, whereas the last two tests use membership in the underlying subsets. The product condition is containment, not equality. No condition that the levels exhaust $R$ is imposed.

## Sources

- C. Schnell, [*Algebraic D-modules*](https://www.math.stonybrook.edu/~cschnell/pdf/notes/d-modules.pdf), Stony Brook 2019 course notes (PDF dated 25 August 2019), Lecture 2, Definition 2.6, p. 7, for increasing linear subspaces and the product containment in a possibly noncommutative algebra over a field; its filtration starts at $F_{-1}=0$ and exhausts the algebra. The semiring, unit axiom and general ordered indices displayed here are as in the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRingFiltration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FilteredAlgebra/Basic.lean#L74 "IsRingFiltration").
