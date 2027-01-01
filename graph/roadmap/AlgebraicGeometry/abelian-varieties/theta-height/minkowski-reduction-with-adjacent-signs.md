# Minkowski reduction with adjacent signs

Let $g\ge 1$ and let $Y$ be a real symmetric positive definite $g\times g$ matrix. There is $U\in\operatorname{GL}_g(\mathbb Z)$ such that $W=U^{\mathsf T}YU$ satisfies both of the following conditions, with indices starting at $1$:

1. For $1\le k\le g$ and $v\in\mathbb Z^g$ with $\gcd(v_k,\ldots,v_g)=1$, one has $v^{\mathsf T}Wv\ge W_{kk}$.
2. For $1\le k<g$ one has $W_{k,k+1}\ge0$.

## Depends on

- An integral matrix is unimodular if its determinant is $1$ or $-1$. These matrices form $\operatorname{GL}_g(\mathbb Z)$.
- [Minkowski reduction without signs](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/is-minkowski-reduced.md), with the indices shifted by one.

## Proof depends on

- [Finiteness of the integral vectors of bounded quadratic form](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/finite-set-of-le.md)
- A finite lexicographic product of well-ordered sets is well ordered, with earlier coordinates taking priority.
- An integral column whose entries have greatest common divisor one extends to a unimodular matrix: elementary integral row operations reduce the column to the first coordinate vector by the Euclidean algorithm.
- A diagonal matrix of signs preserves the greatest common divisor of every coordinate tail.

## Expansion

Check the adjacent sign convention against the source. Among the diagonals of $U^{\mathsf T}YU$ take a lexicographically least one. For a test column $v$ at $k$, extend its tail to a unimodular basis of the last $g-k+1$ coordinates. This gives a change of basis fixing $e_1,\ldots,e_{k-1}$ and taking $e_k$ to $v$. Compare the two diagonals at $k$. A final diagonal sign change can make consecutive pairings nonnegative without affecting minimality.

## Sources

- J.-H. Yang, *Theory of the Siegel Modular Variety*, arXiv:0706.4268v2, for the reduction conditions.
