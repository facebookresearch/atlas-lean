# The forcing term produced by a space-time cutoff

Let $n\ge 1$ be an integer, $U\subset\mathbb R^n$ open, and $0<b<T$. Let $u:U\times(0,T)\to\mathbb R$ be jointly smooth and satisfy $\partial_s u=\Delta_y u$. Here $\nabla_y$ denotes the spatial gradient, $\Delta_y=\sum_{j=1}^n\partial_{y_j}^2$, and the dot denotes the Euclidean inner product. Let $\eta$ be a smooth real function on $\mathbb R^n\times[0,b]$, meaning a restriction of a smooth function on an open neighborhood of that strip. Suppose its support, the closure in the strip of its nonzero set, is a compact subset of $U\times(0,b]$. Define $v=\eta u$ on $U\times(0,b]$ and $v=0$ elsewhere in the strip. On $\mathbb R^n\times(0,b)$ one has

$$
(\partial_s-\Delta_y)v=u(\partial_s-\Delta_y)\eta-2\nabla_y u\cdot\nabla_y\eta,
$$

where the right-hand side is taken to be zero outside $U$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

None.

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), Parabolic Partial Differential Equations, lecture notes, version of 23 June 2017, §1.6, proof of Theorem 1.6.1, p. 23. https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=23
