# Local volume factor of hyperspherical coordinates

Let $n\ge 2$. Use parameters $r>0$, $0<\theta_j<\pi$ for $1\le j\le n-2$, and $0<\theta_{n-1}<2\pi$. Define $\Phi(r,\theta)=(x_1,\ldots,x_n)$ by

$$
 x_i=r\left(\prod_{j=1}^{i-1}\sin\theta_j\right)\cos\theta_i
 \quad(1\le i<n),\qquad
 x_n=r\prod_{j=1}^{n-1}\sin\theta_j.
$$

At each point of this open parameter domain, the absolute Jacobian determinant in the variables $(r,\theta_1,\ldots,\theta_{n-1})$ is

$$
 \left|\det D\Phi(r,\theta)\right|
 =r^{n-1}\prod_{j=1}^{n-2}(\sin\theta_j)^{n-1-j}.
$$

An empty product is one. The last angle, $\theta_{n-1}$, occurs in the map but not in the volume factor.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Jacobian matrix](jacobian-matrix.md)
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../change-of-variables-on-an-injective-differentiable-image.md): item 38 identifies the local volume factor as the absolute determinant of the derivative; item 39 displays this factor for the stated angular parametrization.

## Related topics

- [Change of variables to spherical coordinates](../integral-comp-spherical-symm.md): in three dimensions the local factor has one sine, belonging to the polar angle.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [Chapter 7, items 38–39, p. 196](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=199) (absolute-Jacobian convention and coordinate map), [item 39 continued, p. 197](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=200) (last coordinate and the radial and sine factors in the integrand). Only the local factor is used here.
