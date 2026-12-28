# Concentric-sphere integration of the Laplace kernel

**Lemma (Kinnunen, §4.5, proof of Theorem 4.19, Steps 2–3).** Let $n\ge 2$, let $0<r<1/2$, and let $\Phi$ be the free-space fundamental solution of the negative Laplacian in $\mathbb R^n$. Write $B(0,r)=\{z:|z|<r\}$ for the open Euclidean ball. For $s>0$, let $S_s=\{z:|z|=s\}$ with Euclidean surface measure $dS$, and let $A_n(s)=\int_{S_s}1\,dS$ be its area. Write $\varphi(s)$ for the common value of $|\Phi|$ on $S_s$. Then, with $dz$ denoting Euclidean volume and the origin omitted from the volume integral,

$$
\int_{B(0,r)\setminus\{0\}}|\Phi(z)|\,dz
=\int_0^r\left(\int_{S_s}|\Phi(z)|\,dS(z)\right)ds
=\int_0^r\varphi(s)A_n(s)\,ds.
$$

The first equality uses integration in spherical coordinates. For the second, the radial kernel is constant on each sphere, so its absolute value factors out of the surface integral.

## Depends on

- [Free-space fundamental solution of the negative Laplacian](../../green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§4.4, Definition 4.16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=111), p. 108 (radial kernel); [§4.5, proof of Theorem 4.19, Steps 2–3](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=114), pp. 111–112 (radius range and integration over concentric spheres).
