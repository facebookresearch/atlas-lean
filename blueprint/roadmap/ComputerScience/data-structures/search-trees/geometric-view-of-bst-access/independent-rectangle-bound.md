# Independent rectangle bound

Let $X$ be a permutation access sequence, so that no two points of $P(X)$ share a row or a column. Here $P(X) = \{(x_t+1, t+1)\}$ with one-based keys and times in $\mathbb{R}^2$, and permutation means the keys are distinct. A rectangle spanned by two points of $P(X)$, counted once with increasing time, is _unsatisfied_ if it contains no other point of $P(X)$ in its closed rectangle. Two rectangles are _independent_ if both are unsatisfied and no corner of either rectangle lies strictly inside the other, with strictness via the open rectangle. The _independent rectangle bound_ $\mathrm{IRB}(X)$ is the maximum size of a pairwise independent family of rectangles spanned by points of $P(X)$, where each member is unsatisfied.

## Expansion

Statement prerequisites:

- [Arborally satisfied point sets](arborally-satisfied-set.md)

## Sources

- Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane, Mihai Pătraşcu, "The Geometry of Binary Search Trees", SODA (2009).
