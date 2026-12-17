# Analytic factor of a fundamental matrix at a simple singularity

Let $A$ be an $n\times n$ complex matrix function analytic for $0<|z-a|<r$, where $r>0$. If $a$ is a simple singularity of $w'=A(z)w$, there exist a constant matrix $M\in\mathbb C^{n\times n}$ and a matrix function $U$ analytic on the full disc $|z-a|<r$ such that the columns of

$$
U(z)(z-a)^M
$$

form a basis of solutions on the slit disc $0<|z-a|<r$, $-\pi<\arg(z-a)<\pi$.

Once $U$ in [the fundamental matrix at an isolated singularity](fundamental-matrix-at-an-isolated-singularity.md) is known to have at most a pole of order $N$, the pole is absorbed into the exponent: $U(z)(z-a)^M=\bigl((z-a)^NU(z)\bigr)(z-a)^{M-NI}$.

## Depends on

- [Simple singularity of a complex linear system](simple-singularity-of-a-linear-system.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.

## Proof depends on

- [Fundamental matrix at an isolated singularity](fundamental-matrix-at-an-isolated-singularity.md)
- [At a simple singularity the analytic factor has at most a pole](linear-systems-in-the-complex-domain/analytic-factor-has-at-most-a-pole.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../cauchy-theory/isolated-singularities/riemann-removable-singularity.md)
- [Laurent expansion on an annulus](../cauchy-theory/laurent-expansion.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, Theorem 4.9 and its proof, p. 133, with (4.92), p. 132, and (4.94), p. 133.
