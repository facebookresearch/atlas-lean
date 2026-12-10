# Fundamental matrix at an isolated singularity

Let $a\in\mathbb C$, $r>0$, and suppose the entries of $A:D^*\to\mathbb C^{n\times n}$ are analytic on $D^*=\{z:0<|z-a|<r\}$. There are a constant complex $n\times n$ matrix $M$ and a single-valued analytic matrix $U$ on $D^*$ such that

$$
W(z)=U(z)(z-a)^M
$$

is a fundamental matrix for $w'=A(z)w$: its columns form a basis of solutions on the disc cut along the ray $z-a\in(-\infty,0]$. The matrix power uses that cut; $U$ is defined on the whole punctured disc.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Holomorphic maps of several complex variables are analytic](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)

## Proof depends on

- [Global analytic solutions of linear systems on a simply connected domain](global-solutions-of-analytic-linear-systems.md)

## Expansion

Attach the periodic-system factorization in logarithmic coordinates used in Theorem 4.8, p. 132, by the argument of Theorem 3.15.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.3, Theorem 4.8, p. 132, (4.88)–(4.92).

## Related topics

- [Fundamental matrix of a linear system](../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
