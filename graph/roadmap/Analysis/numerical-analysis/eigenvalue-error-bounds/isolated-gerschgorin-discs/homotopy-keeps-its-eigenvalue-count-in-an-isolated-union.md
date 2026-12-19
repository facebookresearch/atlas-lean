# The diagonal-to-matrix homotopy keeps its eigenvalue count in an isolated union of discs

Let $n\ge1$, let $A=(a_{ij})$ be an $n\times n$ complex matrix, and for $1\le i\le n$ let

$$D_i=\left\{z\in\mathbb C: |z-a_{ii}|\le \sum_{j\ne i}|a_{ij}|\right\}$$

be its Gerschgorin discs. Let $A_0=\operatorname{diag}(a_{11},\ldots,a_{nn})$ and, for $t\in[0,1]$, $A(t)=A_0+t\,(A-A_0)$. Let $I\subseteq\{1,\ldots,n\}$, and let

$$U=\bigcup_{i\in I}D_i,\qquad V=\bigcup_{j\notin I}D_j .$$

If $U\cap V=\varnothing$, then the number of eigenvalues of $A(t)$ in $U$, counted with algebraic multiplicity, is the same for every $t\in[0,1]$.

The statement includes $I=\varnothing$, where $U$ is empty and the count is $0$, and $I=\{1,\ldots,n\}$, where $V$ is empty and the count is $n$ for every $t$, since every eigenvalue of $A(t)$ lies in $D_1\cup\cdots\cup D_n$.

## Depends on

None.

## Proof depends on

- [Gerschgorin discs along the diagonal-to-matrix homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md)
- [Eigenvalue multisets depend continuously on the matrix](../eigenvalue-multisets-depend-continuously-on-the-matrix.md)
- [Matched lists keep their count in each of two separated sets](matched-lists-keep-their-count-in-separated-sets.md)
- Two disjoint nonempty compact subsets of $\mathbb C$ are at positive distance, and a continuous map on the compact interval $[0,1]$ is uniformly continuous.

## Related topics

- [An isolated union of Gerschgorin discs holds as many eigenvalues as discs](eigenvalues-in-an-isolated-union-of-gerschgorin-discs.md)

## Sources

- Y. Saad, [*Numerical Methods for Large Eigenvalue Problems*](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf), revised edition, SIAM, 2011, §3.4, proof of Theorem 3.12, p. 79, the continuity argument along $A(t)=D+tH$, $0\le t\le1$: if $m$ discs of $A$ have a union disjoint from the remaining discs, then for every $t$ the discs of $A(t)$ with the same indices together hold $m$ eigenvalues.
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, Proposition 6, p. 623, with its proof, pp. 623–624: for each connected component of the union of the discs of $A$, the number of eigenvalues of $A(t)$ in it does not depend on $t\in[0,1]$; the proof combines matching continuity of the eigenvalues, uniform continuity on $[0,1]$ and a partition of $[0,1]$ into short subintervals.
