# A sharp three-circle deficit bound for approximation by one harmonic degree

Let $u$ be a nonzero real harmonic function on the open disk $|z|<R$ centred at $0$, with $z=x+iy$. It is the sum of a series $\sum_{n\ge0}u_n$, converging uniformly on each closed disk $|z|\le\rho<R$, where each $u_n$ is a real homogeneous harmonic polynomial in $x,y$ of degree $n$; the $u_n$ are unique, and they are the homogeneous components of $u$. Write $M(s)=\int_0^{2\pi}|u(se^{i\theta})|^2\,d\theta/(2\pi)$ for its circular mean square. Take $h>0$ and $r>0$ with $re^h<R$. Define the three-circle deficit and the best relative squared error on the middle circle by

$$
 D=\frac{M(re^{-h})M(re^h)}{M(r)^2}-1,\qquad
 \eta=\frac{1}{M(r)}\min_{H}\int_0^{2\pi}|u(re^{i\theta})-H(re^{i\theta})|^2\,\frac{d\theta}{2\pi},
$$

where $H$ ranges over real homogeneous harmonic polynomials of any single nonnegative degree, including constants. Then

$$
 0\le\eta\le\frac{D}{\cosh(2h)-1}.
$$

The deficit is zero exactly when $u$ itself is a homogeneous harmonic polynomial, that is, when it has just one nonzero homogeneous component. For $D>0$, equality in the upper bound holds exactly when $u$ has just two nonzero homogeneous components, their degrees are consecutive, and their mean squares on $|z|=r$ are equal. In particular the constant is sharp for every admissible choice of $r,h$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Harmonic functions are smooth](harmonic-functions-are-smooth.md)
- [The planar Laplacian in polar coordinates](../poisson-integral-formula-on-a-disc/fourier-separation/planar-laplacian-in-polar-coordinates.md)
- [Separated harmonic modes bounded at the center of the disc](../poisson-integral-formula-on-a-disc/fourier-separation/separated-modes-bounded-at-the-center.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Expansion

A good expansion links:

- Real homogeneous harmonic polynomials of degree $n\ge1$ in the plane are exactly the real combinations of $\operatorname{Re}z^n$ and $\operatorname{Im}z^n$ (no page yet).
- The expansion of a real harmonic function on a disk into homogeneous harmonic components, converging uniformly on smaller closed disks, with unique components (no page yet; Ivrii, §6.4.1, (6.4.10), printed p. 227, gives the regular disk expansion in these modes).
- The circular mean square of such a series as the sum of the mean squares of its components, $M(s)=\sum_n M_n(r)(s/r)^{2n}$ (no page yet).
- The best approximation on a circle by a single harmonic degree as the component of that degree, by orthogonality of Fourier modes (no page yet).
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.10), printed p. 227, for the regular disk expansion in homogeneous sine and cosine modes, the convention that the homogeneous components above follow.

- G. Lippner and D. Mangoubi, *Harmonic functions on the lattice: absolute monotonicity and propagation of smallness*, Duke Math. J. 164 (2015), 2577–2595, Theorem 1.1 (arXiv:1312.4550), attributes logarithmic convexity of the spherical mean square to Agmon. In the plane this is the nonnegativity of the deficit on this page.

The quantitative deficit bound, its optimal constant and the characterisations of zero deficit and equality are derived here.
