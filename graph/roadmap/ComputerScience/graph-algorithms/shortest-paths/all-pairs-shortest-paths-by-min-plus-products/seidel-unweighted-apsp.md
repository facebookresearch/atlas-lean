# Seidel's O(n^ω log n) unweighted APSP

Seidel showed that all-pairs distances in a connected undirected unweighted graph on $n$ vertices can be computed with $O(\log n)$ multiplications of $n \times n$ integer matrices, hence in time $O(n^{\omega + \eta})$ for every $\eta > 0$, by recursing on the square of the graph and recovering distances from parities.

**Theorem (Seidel, 1995).** Let $M(n)$ be the time needed to multiply two $n \times n$ matrices with integer entries in $\{0, \dots, n\}$ (with arithmetic on $O(\log n)$-bit integers at unit cost). There is a deterministic algorithm that, given a connected undirected graph $G$ without loops or multiple edges on $n \ge 2$ vertices, computes the distance matrix $D = (d_G(u, v))_{u, v}$ in time $O(M(n) \log n)$. Consequently, if $\omega$ is the matrix multiplication exponent, the distance matrix is computable in time $O(n^{\omega + \eta})$ for every $\eta > 0$. The same holds for disconnected graphs, with $d_G(u, v) = \infty$ between components, after computing the components in $O(n^2)$ time.

## Expansion

Let $A$ be the adjacency matrix (zero diagonal) and $G^{2}$ the graph in which $u \ne v$ are adjacent when $d_G(u, v) \le 2$; its adjacency matrix $A'$ is obtained from one multiplication by setting $A'_{uv} = 1$ exactly when $u \ne v$ and ($A_{uv} = 1$ or $(A^{2})_{uv} > 0$), and $A'_{uu} = 0$; the entries of $A^{2}$ alone would lose the edges of $G$ that lie on no path of length two (for a single edge, $A^{2} = I$). If $G^{2}$ is complete, $D = 2J - 2I - A$. Otherwise the algorithm recursively computes the distance matrix $D'$ of $G^{2}$, which satisfies $d_{G^2}(u, v) = \lceil d_G(u, v) / 2 \rceil$. The parity of $d_G(u, v)$ is then recovered from the product $S = D' A$: $d_G(u, v) = 2 d_{G^2}(u, v)$ if $S_{uv} \ge d_{G^2}(u, v) \deg_G(v)$ and $2 d_{G^2}(u, v) - 1$ otherwise. Since the diameter halves at each level and is at most $n - 1$, the recursion depth is $O(\log n)$, with two multiplications per level.

For a disconnected graph, the components are found in $O(n^{2})$ time, the algorithm is run on each component separately (its distance matrix is a diagonal block), and the remaining entries are set to $\infty$; the diagonal of $D$ is $0$.

The formal proof needs the halving identity for distances in $G^{2}$, the parity lemma comparing neighbors' distances, and the depth bound.

Key unstated prerequisites needed before this node is ready for formalization:

- The matrix multiplication exponent $\omega$ and the bound $M(n) = O(n^{\omega + \eta})$ for every $\eta > 0$ over the integers with polynomially bounded entries.
- Distance halving: $d_{G^2}(u, v) = \lceil d_G(u, v)/2 \rceil$ for all vertices $u, v$ of a connected graph.
- The parity lemma: if $d_G(u, v)$ is even then $d_{G^2}(w, u) \ge d_{G^2}(v, u)$ for every neighbor $w$ of $v$, and if it is odd the inequality is reversed with at least one strict instance.

## Depends on

- [Matrix multiplication exponent](../../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Proof depends on

- [Matrix multiplication exponent](../../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Sources

- R. Seidel, "On the all-pairs-shortest-path problem in unweighted undirected graphs", Journal of Computer and System Sciences 51(3) (1995), 400–403, [https://doi.org/10.1006/jcss.1995.1078](https://doi.org/10.1006/jcss.1995.1078) (the main theorem and the algorithm APD with its correctness lemmas).
