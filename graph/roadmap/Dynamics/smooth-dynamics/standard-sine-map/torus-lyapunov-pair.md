# The Lyapunov pair for a smooth area-preserving torus map

Let $F$ be a $C^\infty$ diffeomorphism of the flat two-torus
$\mathbb T^2=(\mathbb R/\mathbb Z)^2$ preserving normalized area $m$.
No ergodicity is assumed. Write $D_zF$ for its derivative at $z$ in flat
coordinates and $\|\cdot\|$ for the Euclidean operator norm. Then
$|\det D_zF|=1$ at every $z$, and the two functions
$z\mapsto\log^+\|D_zF\|$ and $z\mapsto\log^+\|(D_zF)^{-1}\|$ are bounded,
where $\log^+ t=\max(0,\log t)$ for $t>0$ and $\log$ is natural.

On a common invariant Borel set of full area, the two Lyapunov exponents
exist and, in nonincreasing order with multiplicity, are

$$
\bigl(\lambda_+(z),-\lambda_+(z)\bigr),\qquad
\lambda_+(z)=\lim_{n\to\infty}\frac{1}{n}\log\|D_z F^n\|\ge 0.
$$

The [top exponent](torus-top-exponent.md) is measurable and integrable
with respect to $m$. At regular points where it vanishes the spectrum
counts zero twice.

## Depends on

- [Toral dynamical system](../../ergodic-theory/lax-approximation-theorem/toral-dynamical-system.md)
- [The top Lyapunov exponent for torus area](torus-top-exponent.md)
- [Lyapunov spectrum of a smooth dynamical system](../bifurcations-and-chaotic-attractors/lyapunov-spectrum-of-a-smooth-dynamical-system.md)

## Proof depends on

- [Lyapunov flags, multiplicities and the determinant in dimension two](../../ergodic-theory/measured-matrix-cocycles/lyapunov-flags.md)
- [The spectral norm is the largest singular value](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Sources

- ATLAS, *Pesin’s entropy formula for smooth area-preserving torus maps*, revision `ef71538492ad303b6c7319de238b025a49db8e66`, lines 3–7 and 15 (derivative bounds, opposite exponents and integrability).
- ATLAS, [Which vectors grow at which rates?](../../ergodic-theory/measured-matrix-cocycles/lyapunov-flags.md), Expansion, singular values and the two-dimensional case with absolute determinant one.
