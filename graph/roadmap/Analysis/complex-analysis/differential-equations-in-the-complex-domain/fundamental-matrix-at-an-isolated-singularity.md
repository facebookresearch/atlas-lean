# Fundamental matrix at an isolated singularity

Let $a\in\mathbb C$, $r>0$, and suppose the entries of $A:D^*\to\mathbb C^{n\times n}$ are analytic on $D^*=\{z:0<|z-a|<r\}$. There are a constant complex $n\times n$ matrix $M$ and a single-valued analytic matrix $U$ on $D^*$ such that

$$
W(z)=U(z)(z-a)^M
$$

is a fundamental matrix for $w'=A(z)w$: its columns form a basis of solutions on the disc cut along the ray $z-a\in(-\infty,0]$. The matrix power uses that cut; $U$ is defined on the whole punctured disc.

The steps of the proof are in [Proof steps for linear systems in the complex domain](linear-systems-in-the-complex-domain/README.md): in logarithmic coordinates the system is $2\pi i$-periodic, its Floquet factor $P$ is $2\pi i$-periodic, and $U(z)=P(\log(z-a))$ is single-valued.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)

## Proof depends on

- [Global analytic solutions of linear systems on a simply connected domain](global-solutions-of-analytic-linear-systems.md)
- [A linear system near an isolated singularity in logarithmic coordinates](linear-systems-in-the-complex-domain/logarithmic-coordinates-at-an-isolated-singularity.md)
- [Floquet factorization of a periodic linear system in the complex domain](linear-systems-in-the-complex-domain/floquet-factorization-in-the-complex-domain.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, Theorem 4.8 and its proof, p. 132, (4.88)–(4.92).

## Related topics

- [Fundamental matrix of a linear system](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
