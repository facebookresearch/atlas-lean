# Analytic factor of a fundamental matrix at a simple singularity

Let $A$ be an $n\times n$ complex matrix function analytic for $0<|z-a|<r$, where $r>0$. If $a$ is a simple singularity of $w'=A(z)w$, there exist a constant matrix $M\in\mathbb C^{n\times n}$ and a matrix function $U$ analytic on the full disc $|z-a|<r$ such that the columns of

$$
U(z)(z-a)^M
$$

form a basis of solutions on the slit disc $0<|z-a|<r$, $-\pi<\arg(z-a)<\pi$.

## Depends on

- [Holomorphic functions on open subsets of $\mathbb C$](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Principal argument of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-argument-of-a-complex-number/a-phase-chosen-in-one-turn.md)
- [Simple singularity of a complex linear system](simple-singularity-of-a-linear-system.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.

## Proof depends on

- [Fundamental matrix at an isolated singularity](fundamental-matrix-at-an-isolated-singularity.md)
- [Inverse of a matrix exponential](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/inverse-by-negation.md)
- [Derivative of the exponential curve $t\mapsto\exp(tM)$](../../ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Maximum of a continuous real function on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Gronwall’s integral inequality with a constant coefficient](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Product law for exponentials of commuting matrices](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md)
- [Laurent expansion on an annulus](../cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)

## Expansion

Attach the radial Gronwall estimate with coefficient proportional to the reciprocal radius and the resulting finite-pole bound used in Theorem 4.9, p. 133.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.3, Theorem 4.9, p. 133, with (4.92), p. 132, and (4.94), p. 133.
