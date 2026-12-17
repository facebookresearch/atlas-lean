# Localized heat-kernel representation before integration by parts

Let $n\ge 1$ be an integer, $U\subset\mathbb R^n$ open, and $T>0$. Let $u:U\times(0,T)\to\mathbb R$ be jointly smooth and satisfy $\partial_s u=\Delta_y u$, where $\nabla_y$ is the spatial gradient and $\Delta_y=\sum_{j=1}^n\partial_{y_j}^2$. Fix $(x_0,t_0)\in U\times(0,T)$ and $r>0$. For $\rho>0$ write $C_\rho=\{(y,s):\lVert y-x_0\rVert\le\rho,\ t_0-\rho^2\le s\le t_0\}$, using the Euclidean norm. Assume $C_r\subset U\times(0,T)$. Let $\eta$ be the restriction to $\mathbb R^n\times[0,t_0]$ of a smooth function on an open neighborhood of that strip. Assume $0\le\eta\le 1$, $\eta=1$ on $C_{3r/4}$, and the closure in the strip of $\{\eta\ne 0\}$ is contained in the interior of $C_r$ relative to the strip. Write $\Phi$ for the diffusivity-one heat kernel, so $\Phi(z,\tau)=(4\pi\tau)^{-n/2}\exp(-\lVert z\rVert^2/(4\tau))$ for $\tau>0$. Then at every $(x,t)\in C_{r/2}$,

$$
u(x,t)=\int_0^t\!\int_{\mathbb R^n}\Phi(x-y,t-s)\bigl[u(y,s)(\partial_s-\Delta_y)\eta(y,s)-2\nabla_y u(y,s)\cdot\nabla_y\eta(y,s)\bigr]\,dy\,ds.
$$

The bracketed expression is extended by zero outside $U\times(0,t_0]$. The dot is the Euclidean inner product, and the integrals use Lebesgue measure with $0<s<t$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)

## Proof depends on

- [The forcing term produced by a space-time cutoff](heat-cutoff-forcing.md)
- [The heat potential solves the forced equation with zero initial data](heat-potential-zero-initial-data.md)
- [Bounded whole-space heat solutions with zero initial data vanish](bounded-heat-cauchy-uniqueness.md)

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), Parabolic Partial Differential Equations, lecture notes, version of 23 June 2017, §1.6, proof of Theorem 1.6.1, p. 23; see also §1.2, equation (1.2.10) and Theorem 1.2.5, pp. 10–12, and §1.4, Theorems 1.4.6–1.4.7, pp. 18–19. https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=23
