# Local integrability of the Newtonian and logarithmic kernels

Let $n\ge 2$, and let $v_n$ be the volume of the unit ball in $\mathbb R^n$. For $z\ne 0$ set

$$
\Phi(z)=\begin{cases}
-\log |z|/(2\pi), & n=2,\\
|z|^{2-n}/[n(n-2)v_n], & n\ge 3.
\end{cases}
$$

The kernel is integrable near the origin. More precisely, write $I(r)=\int_{B(0,r)}|\Phi(z)|\,dz$, where $B(0,r)$ is the open ball of radius $r$. There is a constant $C$ in dimension two and, for each $n\ge3$, a constant $C_n$ depending only on $n$, such that for all $0<r<1/2$:

$$
I(r)\le C r^2 |\log r|\quad(n=2),\qquad I(r)=C_n r^2\quad(n\ge 3),
$$

where $C$ is a constant and $C_n$ depends only on $n$.

## Depends on

- [Free-space fundamental solution of the negative Laplacian](../../green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): fixes the normalization of the free-space kernel.
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)
- [Concentric-sphere integration of the Laplace kernel](concentric-sphere-integration-of-the-laplace-kernel.md)
- [Sphere area in terms of unit ball volume](sphere-area-in-terms-of-unit-ball-volume.md)
- [Radial logarithmic integral](radial-logarithmic-integral.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§4.4, Definition 4.16 and Remark 4.17(1)](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=111), p. 108 (kernel and integrability at the origin); [§4.5, proof of Theorem 4.19, Steps 2–3](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=114), pp. 111–112 (range of radii and integrals of the normalized kernel).
