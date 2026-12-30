# Fundamental matrix at an isolated singularity

Let $a\in\mathbb C$, $r>0$, and suppose the entries of $A:D^*\to\mathbb C^{n\times n}$ are analytic on $D^*=\{z:0<|z-a|<r\}$. There are a constant complex $n\times n$ matrix $M$ and a single-valued analytic matrix $U$ on $D^*$ such that

$$
W(z)=U(z)(z-a)^M
$$

is a fundamental matrix for $w'=A(z)w$: its columns form a basis of solutions on the disc cut along the ray $z-a\in(-\infty,0]$. The matrix power uses that cut; $U$ is defined on the whole punctured disc.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)

## Proof depends on

- [Derivative of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative $e^t$ of $t\mapsto e^t$.
- [Fibres of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md): the fibres of $\exp$ as cosets of $2\pi i\mathbb Z$.
- [Holomorphy and derivative of the principal logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the derivative $1/z$ on the slit plane.
- [Existence of matrix logarithms](../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/matrix-logarithm-existence.md): existence of a logarithm of an invertible complex matrix.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the addition law for exponentials of commuting matrices.
- [Derivative of the exponential curve in a Banach algebra](../../ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md): differentiability of $t\mapsto\exp(tX)$ for a fixed matrix $X$.
- [Global analytic solutions of linear systems on a simply connected domain](global-solutions-of-analytic-linear-systems.md)

## Expansion

Attach the periodic-system factorization in logarithmic coordinates used in Theorem 4.8, p. 132, by the argument of Theorem 3.15.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.3, Theorem 4.8, p. 132, (4.88)–(4.92).

## Related topics

- [Fundamental matrix of a linear system](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
