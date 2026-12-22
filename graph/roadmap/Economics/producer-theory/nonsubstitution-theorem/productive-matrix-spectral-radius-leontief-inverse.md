# Productive matrices, spectral radius and the Leontief inverse

Let $A$ be a real $n \times n$ matrix with nonnegative entries, and let $\rho(A)$ be its spectral radius. The following are equivalent:

1. $A$ is productive in the sense of [Open Leontief production technology](open-leontief-production-technology.md): there is $x \in \mathbb{R}^n_{+}$ such that every coordinate of $x - A x$ is positive;
2. $\rho(A) \lt 1$;
3. $I - A$ is invertible and $(I - A)^{-1}$ has nonnegative entries.

When they hold, the Neumann series $\sum_{k \ge 0} A^k$ converges to $(I - A)^{-1}$.

## Depends on

- [Open Leontief production technology](open-leontief-production-technology.md)

## Proof depends on

- [No nonnegative recycle balance at spectral radius at least one](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/no-nonnegative-recycle-balance-of-spectral-radius-ge-one.md)
- [A nonnegative inverse of I − B forces ρ(B) < 1](../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/nonnegative-inverse-forces-spectral-radius-below-one.md)
- [Neumann series under a spectral radius below one](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)

## Proof sketch

- (1 implies 2.) Given $x \ge 0$ with $f = x - A x$ strictly positive in every coordinate, $x = f + A x$ is a nonnegative recycle balance with strictly positive forcing $f$; by [No nonnegative recycle balance at spectral radius at least one](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/no-nonnegative-recycle-balance-of-spectral-radius-ge-one.md), this forces $\rho(A) \lt 1$.
- (2 implies 3 and Neumann series.) By [Neumann series under a spectral radius below one](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md), $\sum_{k \ge 0} A^k$ converges to $(I - A)^{-1}$, which is nonnegative as a limit of nonnegative partial sums.
- (3 implies 2.) Direct from [A nonnegative inverse of I − B forces ρ(B) < 1](../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/nonnegative-inverse-forces-spectral-radius-below-one.md).
- (3 implies 1.) With $\mathbf{1}$ the all-ones vector, $x = (I - A)^{-1} \mathbf{1} \ge 0$ satisfies $x - A x = \mathbf{1}$, whose coordinates are all positive.

## Sources

- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Proposition 5.AA.1 and its proof (pp. 156–157): a productive matrix has a nonnegative Leontief inverse given by the Neumann series.
- Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994, Ch. 6, Theorem 2.3 (equivalent conditions for a nonsingular M-matrix, applied to $I - A$).
