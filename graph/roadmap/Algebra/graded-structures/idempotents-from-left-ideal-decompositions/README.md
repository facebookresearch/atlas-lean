# Idempotents from a direct sum of left ideals

Let $R$ be a unital semiring, not necessarily commutative. Suppose $R$ is the internal direct sum of a finite family $(V_i)_{i\in I}$ of left ideals of $R$, viewed as left $R$-modules, with decidable equality on $I$. Write $e_i$ for the $V_i$-coordinate of $1_R$. These elements form a complete family of orthogonal idempotents:

$$e_i^2=e_i,\qquad e_i e_j=0\quad(i\ne j),\qquad \sum_{i\in I} e_i=1_R.$$

The orthogonality equation holds for every ordered pair of distinct indices. It is the **index set** that is finite; the ideals themselves need not be finite sets. If the index set is empty, the last equality reads $0_R=1_R$.

## Idea

Decomposing the identity provides one element in each left ideal. Projection is multiplication on the right by that element; this order matters in a noncommutative semiring.

## Statements

- [A finite left-ideal decomposition gives complete orthogonal idempotents](orthogonality-and-completeness.md)
- [The elements obtained by projecting the identity](coordinates-of-the-identity.md) — defines the elements to which the result applies.
- [Right multiplication gives the projection onto a left ideal](projection-by-right-multiplication.md) — identifies the projections without assuming centrality.
- [Each coordinate of the identity is idempotent](idempotence-of-a-coordinate.md) — gives the single-coordinate conclusion without a finite index set.

## Sources

- Ø. Solberg, [*Lecture Notes for MA3203 Ring Theory*](https://www.math.ntnu.no/emner/MA3203/2018v/lecture-notes-all.pdf), PDF of 20 April 2018, proof of Proposition 33(a), pp. 43–44, for the coordinates of $1$ in a finite decomposition of a left Artinian ring.
