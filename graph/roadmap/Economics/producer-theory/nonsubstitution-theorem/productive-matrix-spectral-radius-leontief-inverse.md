# Productive matrices, spectral radius and the Leontief inverse

Let $A$ be a real $n \times n$ matrix with nonnegative entries, and let $\rho(A)$ be its spectral radius. The following are equivalent:

1. $A$ is productive in the sense of [Open Leontief production technology](open-leontief-production-technology.md): there is $x \in \mathbb{R}^n_{+}$ such that every coordinate of $x - A x$ is positive;
2. $\rho(A) \lt 1$;
3. $I - A$ is invertible and $(I - A)^{-1}$ has nonnegative entries.

When they hold, the Neumann series $\sum_{k \ge 0} A^k$ converges to $(I - A)^{-1}$.

## Remarks

The pages on main for the Leontief inverse assume that every row sum of $A$ is below one. Condition 1 is weaker, and the proof reduces it to that case by a diagonal rescaling.

## Depends on

- [Open Leontief production technology](open-leontief-production-technology.md)

## Proof depends on

- [Neumann series for the Leontief inverse when row sums are below one](../../general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)
- [Invertibility of 1 − A when row sums are below one](../../general-equilibrium/leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md)
- [Leontief inverse is nonnegative when row sums are below one](../../general-equilibrium/leontief-input-output-model/inv-one-sub-nonneg-of-row-sum-lt-one.md)

## Proof sketch

(1 implies 3.) If $x \ge 0$ and $x - A x$ has positive coordinates, then $x \ge A x + (x - A x)$ has positive coordinates because $A x \ge 0$. Let $D = \operatorname{diag}(x)$ and $B = D^{-1} A D$. Then $B \ge 0$ and the $i$-th row sum of $B$ is $(A x)_i / x_i \lt 1$, so the row-sum pages give that $I - B$ is invertible, that $\sum_{k} B^k = (I - B)^{-1}$, and that this inverse is nonnegative. Since $A^k = D B^k D^{-1}$ and $I - A = D (I - B) D^{-1}$, the matrix $I - A$ is invertible with $(I - A)^{-1} = D (I - B)^{-1} D^{-1} = \sum_{k} A^k \ge 0$.

(3 implies 1.) With $\mathbf{1}$ the all-ones vector, $x = (I - A)^{-1} \mathbf{1} \ge 0$ satisfies $x - A x = \mathbf{1}$.

(1 implies 2.) With $B$ as above, the maximal row sum $\theta$ of $B$ is below one, so $B$ has operator norm at most $\theta$ for the maximum norm, and $\rho(A) = \rho(B) \le \theta \lt 1$ because similar matrices have the same eigenvalues.

(2 implies 3.) By Gelfand's formula $\lVert A^k \rVert^{1/k} \to \rho(A) \lt 1$, so the Neumann series converges absolutely; its sum $N$ satisfies $(I - A) N = N (I - A) = I$, and $N \ge 0$ as a limit of nonnegative matrices.

## Sources

- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Proposition 5.AA.1 and its proof (pp. 156–157): a productive matrix has a nonnegative Leontief inverse given by the Neumann series.
- Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994, Ch. 6, Theorem 2.3 (equivalent conditions for a nonsingular M-matrix, applied to $I - A$).
