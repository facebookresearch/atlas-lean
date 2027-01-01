# Algebraically stable Runge–Kutta methods are A-stable

Let $(A,b,c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) with $b_i>0$ for all $i$, and suppose that the symmetric matrix

$$
M=\bigl(b_ia_{ij}+b_ja_{ji}-b_ib_j\bigr)_{i,j=1}^s
$$

is positive semidefinite. Then the method is [A-stable](../a-stability-and-l-stability-of-a-runge-kutta-method.md): for every $z\in\mathbb C$ with $\operatorname{Re}z<0$ the matrix $I-zA$ is invertible and the stability function satisfies $|R(z)|\le1$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [A-stability and L-stability of a Runge–Kutta method](../a-stability-and-l-stability-of-a-runge-kutta-method.md)
- [A positive semidefinite form vanishes exactly on the kernel](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/dot-product-mul-vec-zero-iff.md): only the definition in the hypotheses is needed, namely $v^{\mathsf T}Mv\ge0$ for every real vector $v$ when $M$ is real symmetric.

## Proof depends on

- [Squared-modulus balance for a Runge–Kutta stage solution](squared-modulus-balance-for-a-runge-kutta-stage-solution.md)
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md): apply the criterion to $I-zA$ over $\mathbb C$.
- [Invertibility criterion for a rank-one update](../../../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/matrix-determinant-lemma/is-unit-add-vec-mul-vec-iff.md): take both update vectors zero, so a nonzero determinant over $\mathbb C$ gives invertibility.
- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md): item 1, with $h=1$, $\lambda=z$ and $y_0=1$, after invertibility is established.

## Expansion

Check the statement against the source on algebraic stability credited below, with an exact theorem and page. Apply the squared-modulus balance first to an arbitrary homogeneous stage solution: a nonzero stage vector would force $|y_1|^2<0$. Only then use a step from $y_0=1$ to bound the stability function.

## Sources

The main result is derived here. The definition of A-stability is that of the [page linked above](../a-stability-and-l-stability-of-a-runge-kutta-method.md), and the following source is credited for the condition on $M$.

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.12, on algebraic stability (not read; unverified).
