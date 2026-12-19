# Irreducible matrix

Let $n \ge 1$ and let $A = (a_{ij})$ be an $n \times n$ real or complex matrix. Its directed adjacency graph has vertices $1, \dots, n$ and an edge from $i$ to $j$ whenever $i \ne j$ and $a_{ij} \ne 0$. Call $A$ *irreducible* when this graph is strongly connected: every vertex reaches every other vertex along a directed path, paths of length zero allowed ([support irreducibility](is-support-irreducible.md)). In particular every $1 \times 1$ matrix is irreducible.

Then $A$ is irreducible exactly when there is no permutation matrix $P$ and no integer $k$ with $0 < k < n$ such that

$$P A P^{\mathsf T} = \begin{pmatrix} A_{11} & A_{12} \\ 0 & A_{22} \end{pmatrix}$$

with square diagonal blocks $A_{11}$ of size $k$ and $A_{22}$ of size $n - k$, that is, such that $(P A P^{\mathsf T})_{ij} = 0$ whenever $i > k \ge j$.

## Remarks

The source's claims beyond the statement above. Demmel's notes observe that the model problem, the matrix of the discretized two-dimensional Poisson equation on a mesh, is irreducible since a mesh is strongly connected (Lecture 12, the paragraph after the definition of an irreducible matrix).

Other pages state these related results. [Of reachable](of-reachable.md) gives a sufficient condition for irreducibility, which covers a connected mesh whose edges carry nonzero matrix entries in both directions. [Is Support Irreducible iff cut](is-support-irreducible-iff-cut.md) and [Is Support Irreducible iff no zero lower block](is-support-irreducible-iff-no-zero-lower.md) state the same criterion with an arbitrary cut of the indices and with a relabeling into two blocks. [Support irreducibility of the transpose](is-support-irreducible-transpose-iff.md) states that $A$ is irreducible exactly when $A^{\mathsf T}$ is.

## Sources

- J. W. Demmel, Math 221 (Applied Numerical Linear Algebra), University of California, Berkeley, Fall 2024, typed notes of Lecture 12 (Splitting Methods, 12 November 2024), the definition of an irreducible matrix before Theorem 2. <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 4.2.3, the proof of Theorem 4.7 (a path in the adjacency graph between any two vertices). <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
