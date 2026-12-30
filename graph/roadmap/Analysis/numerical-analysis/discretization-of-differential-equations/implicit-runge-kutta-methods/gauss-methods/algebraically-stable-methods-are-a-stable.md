# Algebraically stable Runge–Kutta methods are A-stable

Let $(A,b,c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) with $b_i>0$ for all $i$, and suppose that the symmetric matrix

$$
M=\bigl(b_ia_{ij}+b_ja_{ji}-b_ib_j\bigr)_{i,j=1}^s
$$

is positive semidefinite. Then the method is [A-stable](../a-stability-and-l-stability-of-a-runge-kutta-method.md): for every $z\in\mathbb C$ with $\operatorname{Re}z<0$ the matrix $I-zA$ is invertible and the stability function satisfies $|R(z)|\le1$.

## Depends on

- [A-stability and L-stability of a Runge–Kutta method](../a-stability-and-l-stability-of-a-runge-kutta-method.md)

## Proof depends on

- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md): identifies $R(z)$ with the factor of one step on the test equation.

## Expansion

A good expansion:

- checks the statement against the source on algebraic stability credited below, with an exact theorem and page;
- gives a page to the identity for $|y_1|^2-|y_0|^2$ on the test equation, in which the matrix $M$ appears;
- derives from it the invertibility of $I-zA$ and the bound for $R(z)$.

## Sources

The main result is derived here. The definition of A-stability is that of the [page linked above](../a-stability-and-l-stability-of-a-runge-kutta-method.md), and the following source is credited for the condition on $M$.

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.12, on algebraic stability (not read; unverified).
