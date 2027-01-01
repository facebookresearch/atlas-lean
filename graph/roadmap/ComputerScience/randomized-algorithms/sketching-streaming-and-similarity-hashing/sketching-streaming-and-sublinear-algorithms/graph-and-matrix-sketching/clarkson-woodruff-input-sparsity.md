# Clarkson–Woodruff: low-rank approximation and regression in input-sparsity time

Clarkson and Woodruff showed that a CountSketch matrix with a number of rows polynomial in $r/\varepsilon$, where $r$ is the rank, is a subspace embedding and can be applied in time linear in the number of nonzeros, giving least-squares regression and low-rank approximation in input-sparsity time.

**Theorem (Clarkson–Woodruff, 2017).** For integers $t, n \ge 1$, a *CountSketch matrix* $S \in \mathbb{R}^{t \times n}$ has exactly one nonzero entry in each column, equal to $\sigma(j) \in \{-1, +1\}$ and placed in row $h(j) \in [t]$, where the bucket function $h \colon [n] \to [t]$ and the sign function $\sigma \colon [n] \to \{\pm 1\}$ are independent, $h$ uniformly random (each $h(j)$ uniform on $[t]$, independently over $j$) and $\sigma$ a vector of independent uniform signs, as in the source's definition of the sparse embedding matrix. For every $\varepsilon \in (0, 1)$ and integer $r \ge 1$ there is $t = \mathrm{poly}(r/\varepsilon)$ such that, for every matrix $U \in \mathbb{R}^{n \times c}$ of rank at most $r$, with probability at least $9/10$,

$$
(1 - \varepsilon)\,\|U x\|_2 \le \|S U x\|_2 \le (1 + \varepsilon)\,\|U x\|_2 \quad \text{for all } x \in \mathbb{R}^{c} .
$$

The product $SU$ is computed in $O(\mathrm{nnz}(U) + tc)$ arithmetic operations, where $\mathrm{nnz}(U)$ is the number of nonzero entries (the term $tc$ initializes the output). Consequences: (i) for $A \in \mathbb{R}^{n \times d}$ and $b \in \mathbb{R}^{n}$, applying the embedding with accuracy $\varepsilon/3$ to the column space of the $n \times (d+1)$ matrix $[A\ b]$ (rank at most $d + 1$) and solving the sketched least-squares problem yields, with probability at least $9/10$, a vector $x'$ with $\|A x' - b\|_2 \le (1 + \varepsilon) \min_{x} \|A x - b\|_2$, in $O(\mathrm{nnz}(A) + \mathrm{nnz}(b)) + \mathrm{poly}(d/\varepsilon)$ arithmetic operations; (ii) for $A \in \mathbb{R}^{n \times d}$ and $1 \le k \le \min(n, d)$, a matrix $L R$ of rank at most $k$, output as factors $L \in \mathbb{R}^{n \times k}$, $R \in \mathbb{R}^{k \times d}$ of inner dimension $k$ (exact rank $k$ cannot be required: for $A = 0$ the only admissible output is $LR = 0$), with $\|A - LR\|_F \le (1 + \varepsilon) \min_{\mathrm{rank}(B) \le k} \|A - B\|_F$ is found with constant probability in $O(\mathrm{nnz}(A)) + (n + d)\,\mathrm{poly}(k/\varepsilon)$ arithmetic operations.

## Expansion

Replacing $U$ by an orthonormal basis of its column space, the unsquared embedding property $\|SUy\|_2 \in [(1 - \varepsilon)\|y\|_2, (1 + \varepsilon)\|y\|_2]$ for all $y$ is equivalent to the spectral inclusion of all eigenvalues of $U^{\top} S^{\top} S U$ in $[(1 - \varepsilon)^2, (1 + \varepsilon)^2]$. It is implied by the Gram bound $\|U^{\top} S^{\top} S U - I\|_2 \le \varepsilon$, since $[1 - \varepsilon, 1 + \varepsilon] \subseteq [(1 - \varepsilon)^2, (1 + \varepsilon)^2]$ for $\varepsilon \in (0, 1)$, but it is not equivalent to it with the same $\varepsilon$: a single direction stretched by $1 + \varepsilon$ satisfies the embedding property while its Gram error is $2\varepsilon + \varepsilon^2 \gt \varepsilon$. The proof establishes the Gram bound, which suffices. Clarkson and Woodruff split the rows of $U$ into the few rows of large leverage score, which are hashed into distinct buckets with good probability, and the remaining rows of small leverage, for which a second-moment computation using the independence of the signs bounds the Frobenius norm of the error matrix. For regression the sketch must embed the span of the columns of $[A\ b]$, not only of $A$, so that $\|S(Ax - b)\|_2 = (1 \pm \eta)\|Ax - b\|_2$ for all $x$, where $\eta$ is the embedding accuracy; then the minimizer $x'$ of the sketched problem, a $t \times (d+1)$ problem solved in $\mathrm{poly}(d/\varepsilon)$ time, satisfies $\|Ax' - b\|_2 \le \frac{1 + \eta}{1 - \eta} \min_x \|Ax - b\|_2$ when the embedding has accuracy $\eta$, and $\frac{1 + \varepsilon/3}{1 - \varepsilon/3} \le 1 + \varepsilon$ for $\varepsilon \in (0, 1)$, which is why the embedding accuracy is set to $\varepsilon/3$. Low-rank approximation sketches the row space, projects onto it and solves a small problem; the output is kept in factored form so that no dense $n \times d$ matrix is formed.

Key unstated prerequisites needed before this node is ready for formalization:

- Oblivious subspace embeddings, their equivalence with the spectral inclusion $[(1 - \varepsilon)^2, (1 + \varepsilon)^2]$ for $U^{\top} S^{\top} S U$, and the sufficient Gram bound $\|U^{\top} S^{\top} S U - I\|_2 \le \varepsilon$ for orthonormal $U$.
- Leverage scores and the singular value decomposition, used to split heavy and light rows.
- The sketch-and-solve argument: an embedding of the span of $[A\ b]$ turns the sketched least-squares minimizer into a $(1 + O(\varepsilon))$-approximation.

## Depends on

- [Oblivious Johnson–Lindenstrauss distributions and $\ell_2$-subspace embeddings](../johnson-lindenstrauss-optimality-and-metric-embeddings/subspace-embedding-and-oblivious-jl.md)

## Proof depends on

- [Oblivious Johnson–Lindenstrauss distributions and $\ell_2$-subspace embeddings](../johnson-lindenstrauss-optimality-and-metric-embeddings/subspace-embedding-and-oblivious-jl.md)
- [Kane-Nelson sparse Johnson-Lindenstrauss transform with O(eps^-1 log(1/delta)) nonzeros per column](../johnson-lindenstrauss-optimality-and-metric-embeddings/sparse-johnson-lindenstrauss-transform.md)
- [Real singular value decomposition](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Sources

- K. L. Clarkson and D. P. Woodruff, “Low-Rank Approximation and Regression in Input Sparsity Time”, *Journal of the ACM* 63(6) (2017), 1–45, [doi:10.1145/3019134](https://doi.org/10.1145/3019134) (main theorems).
