# Hyperbolicity of the product of two wave operators

Let $a,b>0$ be two different constant wave speeds and let $\Delta_x$ be the Euclidean Laplacian in the space variables. The fourth-order equation

$$(\partial_t^2-a^2\Delta_x)(\partial_t^2-b^2\Delta_x)u=0$$

is strictly hyperbolic with respect to time: for each nonzero spatial covector $\xi$, the polynomial $(\tau^2-a^2|\xi|^2)(\tau^2-b^2|\xi|^2)$ in $\tau$, obtained from the operator acting on $e^{i(x\cdot\xi+t\tau)}$, has four distinct real roots. This is the sense in which Ivrii's informal classification of this example as hyperbolic is read here. The distinct-speed assumption concerns the two factors of a single operator; it is not an interface condition between two media.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): each factor has the spatial Laplacian of the Euclidean wave equation, with the time variable scaled to allow a constant speed; the classification does not prescribe initial data.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in orthonormal spatial coordinates the Laplacian is the sum of the spatial second derivatives. The time derivative is not part of this Laplacian.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): use the plane wave $e^{i(x\cdot\xi+t\tau)}$ to read off the time-characteristic polynomial. Each factor gives $-\tau^2+c^2|\xi|^2$ at speed $c$; for $\xi\ne0$ the two distinct positive speeds yield four distinct real roots.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=33), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 1.B, §1.B.2, (1.B.11), printed p. 23. The text classifies the product as hyperbolic for distinct squared speeds and sets the coincident-speed case apart. The characteristic-root calculation is an independent verification of that classification.
