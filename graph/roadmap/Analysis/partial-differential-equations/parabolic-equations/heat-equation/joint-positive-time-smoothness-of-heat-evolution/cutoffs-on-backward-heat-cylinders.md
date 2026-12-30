# Cutoffs on backward heat cylinders

Let $U\subseteq\mathbb R^n$ be open, $T>0$ and $(x_0,t_0)\in U_T=U\times(0,T]$. For $\rho>0$ write

$$
Q_\rho=\{(y,s):\|y-x_0\|\le\rho,\quad t_0-\rho^2\le s\le t_0\}.
$$

Fix $r>0$ with $Q_r\subseteq U_T$. A cutoff for these cylinders is a smooth function $\eta:\mathbb R^n\times[0,t_0]\to[0,1]$ equal to one on $Q_{3r/4}$ and zero outside $Q_r$ in the strip.

Such a cutoff exists. For every such $\eta$, the time derivative $\partial_s\eta$, spatial gradient $\nabla_y\eta$ and spatial Laplacian $\Delta_y\eta$ vanish on a relative neighbourhood of $Q_{r/2}$ in the strip. Derivatives at the ends of the time interval are taken from within it.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Parabolic boundary of a space-time cylinder](../parabolic-boundary.md): space first here.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Gradient of a scalar function](../../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [A cutoff that rises from zero to one](../../../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md)
- [Regularity of a composite](../../../../calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md)

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), [*Parabolic Partial Differential Equations*](https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=23), 23 June 2017, §1.1, pp. 6–7 (cylinder and derivatives); §1.6, proof of Theorem 1.6.1, p. 23 (three nested cylinders, choice of cutoff and exclusion of the kernel singularity).
