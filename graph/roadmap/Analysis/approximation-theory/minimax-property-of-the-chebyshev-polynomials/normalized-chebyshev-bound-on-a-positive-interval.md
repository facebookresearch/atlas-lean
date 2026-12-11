# Normalized Chebyshev bound on a positive interval

For real numbers $0<a<c$ and an integer $m\ge0$, put $\kappa=c/a$ and $\rho=(\sqrt\kappa-1)/(\sqrt\kappa+1)$. There is a real polynomial $p$ of degree at most $m$ with $p(0)=1$ such that $|p(t)|\le 2\rho^m$ for every $t\in[a,c]$.

## Depends on

None.

## Proof depends on

Its proof uses the inputs listed under Expansion: the trigonometric and exterior formulas for the Chebyshev polynomials of the first kind.

## Background

- [Minimax property of the Chebyshev polynomials](inv-two-pow-le-of-forall-abs-eval-le.md): the related problem with a monic normalization instead of normalization at an exterior point.

## Expansion

Let $T_m$ be the Chebyshev polynomial of the first kind and map $[a,c]$ to $[-1,1]$ by $t\mapsto (c+a-2t)/(c-a)$. Divide its composition with $T_m$ by $T_m((c+a)/(c-a))$ to normalize the value at $0$. Use $|T_m(x)|\le1$ on $[-1,1]$ and the exterior evaluation formula at $(c+a)/(c-a)>1$. The reciprocal of this denominator is $2\rho^m/(1+\rho^{2m})$, which is at most $2\rho^m$. The assertion needs existence of this polynomial, not optimality or uniqueness of the minimizer.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.1, pp. 208–210, (6.109), (6.111) and Theorem 6.25 with the formula following (6.113) for an exterior point on the left.
- J. Demmel, [*Applied Numerical Linear Algebra*, MA221 Lecture 16](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_16.txt), fall 2024, properties (c) and (f) and the normalized polynomial $q_k$ in the CG analysis.
