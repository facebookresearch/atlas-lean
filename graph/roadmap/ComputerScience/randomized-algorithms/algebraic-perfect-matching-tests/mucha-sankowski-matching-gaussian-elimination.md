# Mucha–Sankowski maximum matching in matrix multiplication time

Mucha and Sankowski find a maximum matching of a general $n$-vertex graph by Gaussian elimination on a random substitution of its Tutte matrix, in $O(n^{\omega})$ time, the cost of multiplying two $n \times n$ matrices. The algorithm is randomized and correct with high probability.

**Theorem (Mucha and Sankowski, 2004).** Let $\alpha \in (2, 3]$ be a real number such that two $N \times N$ matrices over any field can be multiplied with $O(N^{\alpha})$ field operations. There is a randomized algorithm that, given a finite simple undirected graph $G$ with $n \ge 2$ vertices (by its adjacency matrix), runs in time

$$
O(n^{\alpha}),
$$

counting arithmetic operations in a prime field $\mathbb{Z}_p$ with $p$ bounded by a polynomial in $n$ at unit cost, and outputs a maximum matching of $G$ with probability at least $1 - n^{-c}$, for any constant $c \ge 1$ fixed in advance (the constant in the time bound depends on $c$). The same holds in particular for bipartite graphs. Since every $\alpha$ greater than the matrix multiplication exponent $\omega$ is admissible, the running time is $O(n^{\omega + \varepsilon})$ for every $\varepsilon > 0$.

## Expansion

Substitute independent uniformly random elements of $\mathbb{Z}_p$ for the indeterminates of the Tutte matrix $T_G$, obtaining $A$. By the Schwartz–Zippel lemma applied to the determinant of a maximum nonsingular principal submatrix of $T_G$ (a nonzero polynomial of degree at most $n$), with probability at least $1 - n/p$ the rank of $A$ equals the rank of $T_G$, which is twice the size of a maximum matching; this is the only bad event, and with $p \ge n^{c+1}$ it has probability at most $n^{-c}$. A maximum-rank nonsingular principal submatrix of $A$ is found by Gaussian elimination, and its index set is the vertex set of a maximum matching, so it suffices to find a perfect matching in a graph $G$ whose evaluated Tutte matrix $A$ is nonsingular.

For that, the numerical criterion is one-directional. If $uv \in E(G)$ and $(A^{-1})_{uv} \ne 0$, then the matrix obtained from $A$ by deleting rows and columns $u, v$ is nonsingular (its determinant is a nonzero multiple of $(A^{-1})_{uv} \det A$), so the Tutte matrix of $G - u - v$ is symbolically nonsingular and $G - u - v$ has a perfect matching; thus $uv$ lies in a perfect matching of $G$. The converse fails for a particular evaluation: an edge in a perfect matching can have $(A^{-1})_{uv} = 0$ (for $K_4$, setting the variable of edge $34$ to zero while keeping $A$ nonsingular makes $(A^{-1})_{12} = 0$). An admissible edge nevertheless exists at every vertex $u$, because $\sum_v A_{uv} (A^{-1})_{vu} = 1$ and $A_{uv} \ne 0$ only for edges $uv$. Choosing such an edge, removing its endpoints and updating the inverse by a rank-two Schur complement is one step of Gaussian elimination; the updated matrix is again a nonsingular evaluation of a Tutte matrix. The new ingredient is to perform these eliminations lazily in blocks, recursively, so that all $n/2$ steps together cost a constant number of matrix multiplications and inversions, $O(n^{\alpha})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Tutte's matrix theorem and the Schwartz–Zippel lemma, with the global bad-evaluation probability at most $n/p$.
- Lovász: the rank of $T_G$ equals twice the maximum matching size, and a maximum nonsingular principal submatrix spans a graph with a perfect matching.
- The one-directional numerical Rabin–Vazirani criterion for an actual edge with nonzero inverse entry, the existence of such an edge at every vertex, and Schur-complement updates of the inverse.
- Fast matrix inversion and LUP decomposition in $O(n^{\alpha})$ field operations (Bunch–Hopcroft) for $\alpha > 2$.

## Depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Proof depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)
- [Tutte's matrix theorem and Lovász's randomized matching test](tutte-matrix-theorem.md)
- [Tutte-Berge min-max formula for the maximum matching size](../../../GraphTheory/matchings-and-flows/gallai-edmonds-structure-and-blossoms/tutte-berge-min-max-formula.md)
- [Bunch–Hopcroft inversion and LU via fast matrix multiplication](../../algebraic-and-numerical-algorithms/matrix-multiplication-algorithms/fast-algebraic-algorithms/bunch-hopcroft-inversion.md)

## Sources

- M. Mucha and P. Sankowski, "Maximum matchings via Gaussian elimination", Proceedings of the 45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004), 248–255, [https://doi.org/10.1109/focs.2004.40](https://doi.org/10.1109/focs.2004.40) (main theorem, the randomized $O(n^{\omega})$ maximum matching algorithm for general graphs, stated in Section 1; the random-evaluation elimination and its block-recursive schedule in the body).
