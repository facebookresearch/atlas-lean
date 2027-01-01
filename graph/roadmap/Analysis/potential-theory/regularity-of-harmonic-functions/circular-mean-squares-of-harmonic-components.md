# The circular mean square of a harmonic function on a disk is the sum of those of its homogeneous components, and each component is the best approximation of its degree

Let $u$ be a real harmonic function on the open disk $|z|<R$ in the plane. By the conjugate power expansion at $0$ there are $c_0\in\mathbb R$ and $c_n\in\mathbb C$ with $u=\sum_{n\ge0}u_n$, where $u_0=c_0$ and $u_n(z)=2\operatorname{Re}(c_nz^n)$ for $n\ge1$, converging uniformly on each closed disk $|z|\le\rho<R$; each $u_n$ is a real homogeneous harmonic polynomial of degree $n$ or zero. Write $M_v(s)=\int_0^{2\pi}|v(se^{i\theta})|^2\,d\theta/(2\pi)$ for $0<s<R$. Then:

1. The components are unique: if $u=\sum_nv_n$ uniformly on some circle $|z|=s$, $0<s<R$, with each $v_n$ a real homogeneous harmonic polynomial of degree $n$ or zero, then $v_n=u_n$ for every $n$.
2. $M_{u_n}(s)=M_{u_n}(r)(s/r)^{2n}$ for $0<r,s<R$, and $M_u(s)=\sum_{n\ge0}M_{u_n}(s)$.
3. For each $n\ge0$ and $0<r<R$, among real polynomials $H$ that are homogeneous harmonic of degree $n$ or zero (all real constants, including $0$, for $n=0$), $\int_0^{2\pi}|u-H|^2(re^{i\theta})\,d\theta/(2\pi)$ is minimal exactly for $H=u_n$, with minimum $M_u(r)-M_{u_n}(r)$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Conjugate power expansions of planar harmonic functions](../harmonic-functions-in-the-plane/conjugate-power-expansions-of-planar-harmonic-functions.md): the expansion at the centre.

## Proof depends on

- [Spherical harmonics on the round sphere](../../harmonic-analysis/spherical-harmonics/README.md): the unit-circle basis $\cos(n\theta),\sin(n\theta)$ of the traces of homogeneous harmonic polynomials of degree $n\ge1$.
- [Orthonormality of the circle characters](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)
- [Orthogonal decomposition and best approximation along an orthonormal family](../../hilbert-spaces/separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md): the best approximation is the orthogonal projection.
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- A series of continuous functions converging uniformly on a compact interval can be integrated termwise (plain text).

## Expansion

- Formalize the mean squares of the homogeneous components of a harmonic function on a disk.

## Sources

- The result is derived here.
