# Neumann eigenvalues and eigenfunctions on [0, π]

Consider the eigenvalue problem

$$
x''+\lambda x=0,\quad x'(0)=0,\quad x'(\pi)=0,
$$

where $\lambda$ is a real number and $x$ is a function of $t$ with second derivative satisfying the equation and the two boundary conditions. A number $\lambda$ is an eigenvalue when there is a solution $x$, not identically zero, and such an $x$ is a corresponding eigenfunction. The positive eigenvalues are

$$
\lambda_k=k^2\qquad\text{with an eigenfunction}\qquad x_k=\cos(kt)\qquad\text{for all integers }k\geq1,
$$

and there is another eigenvalue

$$
\lambda_0=0\qquad\text{with an eigenfunction}\qquad x_0=1.
$$

There are no negative eigenvalues: no $\lambda<0$ admits a solution $x$, not identically zero.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Expansion

- Prove that every solution of $x''+\lambda x=0$ is $A\cos(\sqrt{\lambda}\,t)+B\sin(\sqrt{\lambda}\,t)$ for $\lambda>0$, $At+B$ for $\lambda=0$, and $A\cosh(\sqrt{-\lambda}\,t)+B\sinh(\sqrt{-\lambda}\,t)$ for $\lambda<0$ (Lebl, §2.2).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.1, Example 4.1.4, eigenvalues $k^2$ for integers $k\geq1$ with eigenfunctions $\cos(kt)$, eigenvalue $0$ with eigenfunction $1$, and no negative eigenvalues.
