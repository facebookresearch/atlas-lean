# Element growth in Gaussian elimination with partial pivoting

Let $K$ be a linearly ordered field, such as $\mathbb{R}$, let $n$ be a natural number and let $A = (a_{ij})$ be an $(n + 1) \times (n + 1)$ matrix over $K$. [Gaussian elimination with partial pivoting](factor.md) runs on $A$ in exact arithmetic over $K$: at step $k = 1, \dots, n$, it exchanges row $k$ of the current matrix with the first of the rows $k, \dots, n + 1$ whose entry in column $k$ has the largest absolute value, and then subtracts from each row $i > k$ the multiple $m_i = b_{ik} / b_{kk}$ of row $k$, where $b_{ik}$ and $b_{kk}$ are the entries of the current matrix in column $k$ and $m_i = 0$ when the pivot $b_{kk}$ is zero (the entries below it are then zero as well). The upper factor $U = (u_{ij})$ it produces satisfies

$$\max_i |u_{ij}| \le 2^n \max_i |a_{ij}| \quad \text{for every column } j.$$

## Remarks

For an $m \times m$ matrix with $m \ge 1$, the bound reads $\max_i |u_{ij}| \le 2^{m-1} \max_i |a_{ij}|$, as in the source. For a nonsingular $A$, the elimination factors the row-permuted matrix as $LU$, with $L$ unit lower triangular and $U$ upper triangular, and the entries of $L$ have absolute value at most $1$.

The bound on $U$ is what makes the [backward error of Gaussian elimination](exists-add-mul-vec-eq-of-is-fl-lu.md), proportional to $|\hat L|\,|\hat U|$, small relative to $A$ in practice: the worst case is attained only by rare matrices, and observed growth is far smaller.

## Related topics

- [Backward error of floating-point LU factorization](exists-add-mul-vec-eq-of-is-fl-lu.md)

## Sources

- J. W. Demmel, Math 221 (Applied Numerical Linear Algebra), University of California, Berkeley, Fall 2024, typed notes of Lecture 5 (Gaussian elimination, 19 September 2024), the LU decomposition theorem and its corollary for a nonsingular $n \times n$ matrix ($A = PLU$ with $L$ unit lower triangular and $U$ nonsingular upper triangular), the definition of the pivot growth factor and, under "(1) Simplest, and standard, approach, used in most libraries", the row exchange that makes the pivot the largest entry of its column, so that $|L_{21}| \le 1$, and the theorem stated for partial pivoting ("with GEPP, $|L| \le 1$ and $\max(|U(:,i)|) \le 2^{n-1}\max(|A(:,i)|)$") with the remarks after it: the worst case "hardly ever happens (only very small family of matrices where this occurs)", and empirically the growth factor is below $n^{2/3}$; then the error bound in terms of the pivot growth. <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_05.txt>
