# Truncation of a compact self-adjoint operator to its largest eigenvalues of each sign

Let $T$ be a compact self-adjoint operator on a complex Hilbert space, with its [positive and negative eigenvalue lists](positive-and-negative-eigenvalue-lists.md) $p_j$, $q_j$ and vectors $e_j$, $f_j$ as on that page. For an integer $N\ge0$ let

$$
T_Nx=\sum_{j\le N,\ p_j>0}p_j\langle e_j,x\rangle e_j-\sum_{j\le N,\ q_j>0}q_j\langle f_j,x\rangle f_j .
$$

Then $T_N$ is a self-adjoint operator of rank at most $2N$, its lists are $p_1,\dots,p_N,0,0,\dots$ and $q_1,\dots,q_N,0,0,\dots$, and

$$
\|T-T_N\|=\max\{p_{N+1},q_{N+1}\},
$$

which tends to $0$ as $N\to\infty$.

## Depends on

- [Positive and negative eigenvalue lists of a compact self-adjoint operator](positive-and-negative-eigenvalue-lists.md)

## Proof depends on

- [Positive and negative eigenvalue lists of a compact self-adjoint operator](positive-and-negative-eigenvalue-lists.md), item 2
- [Bessel's inequality](../../../hilbert-spaces/separable-hilbert-spaces/bessel-inequality.md) and [Orthogonal decomposition and best approximation along an orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md)

## Expansion

Compare the statement with the approximation by operators of finite rank in the cited book.

## Related results

- [Finite-rank approximation of compact self-adjoint operators](exists-finite-rank-approx.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.6 and (6.6), printed p. 160: background, for the spectral decomposition of a compact self-adjoint operator.

The statement in this form and its proof are derived here.
