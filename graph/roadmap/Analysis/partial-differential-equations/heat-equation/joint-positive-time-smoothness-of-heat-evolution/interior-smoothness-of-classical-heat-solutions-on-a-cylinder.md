# Interior smoothness of a classical heat solution on a bounded cylinder

Let $U\subset\mathbb R^n$ be a bounded domain, let $T>0$ and write $U_T=U\times(0,T]$. Suppose the real function $u$ is classical on this cylinder: it has continuous spatial derivatives through order two and a continuous first time derivative, and satisfies

$$
\partial_t u=\Delta_xu,\qquad \Delta_xu=\sum_{j=1}^n\partial_{x_j}^2u.
$$

Then $u$ is jointly $C^\infty$ in the interior $U\times(0,T)$. This is an interior conclusion; no smoothness of the initial data is asserted.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Space-time cylinder](../../weak-solutions-of-parabolic-equations/cylinder.md): here the spatial coordinate is written first.
- [The class `C^{2,1}(Ω̄ × (0, ∞))`](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-c21.md): the required derivatives on the cylinder are classical derivatives.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): use the Euclidean spatial Laplacian.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): localization keeps the derivatives of the cutoff away from the point where the kernel is singular, allowing differentiation of the resulting integral.

## Expansion

Attach the localized heat-kernel representation after multiplication by the space-time cutoff, including the integration by parts that moves derivatives onto the kernel, as in the proof of Theorem 1.6.1, p. 23.

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), [*Parabolic Partial Differential Equations*, version of 23 June 2017, §1.6, Theorem 1.6.1](https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=22), pp. 22–23; the cylinder and differentiability conventions are in §1.1, pp. 6–7. The equation has diffusivity one.
- Gautam Iyer, [*Brief notes on Introduction to Differential Equations*, “The heat equation,” Proposition 24](https://www.math.cmu.edu/~gautam/c/2026-632/notes/heat.html#p-interior-regularity), Carnegie Mellon 21-632, 2026 (course page © 2026, read 11 December 2026); independent interior regularity statement and cutoff proof sketch.

## Related topics

- [The heat convolution is smooth at positive time](../heat-convolution-smooth.md): smoothness for a whole-space convolution of bounded data rather than an arbitrary solution on the cylinder.
