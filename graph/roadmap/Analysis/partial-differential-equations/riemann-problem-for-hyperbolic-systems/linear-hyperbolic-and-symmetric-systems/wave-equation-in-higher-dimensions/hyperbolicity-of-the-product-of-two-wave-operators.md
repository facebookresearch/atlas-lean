# Hyperbolicity of the product of two wave operators

Let $n\ge1$, write $x=(x_1,\ldots,x_n)\in\mathbb R^n$ for the space variables and $t\in\mathbb R$ for time, and let $\Delta_x=\sum_{j=1}^n\partial_{x_j}^2$ be the Euclidean Laplacian in the space variables. Let $a,b>0$ be two different constant wave speeds. The claim concerns only the fourth-order operator

$$P=(\partial_t^2-a^2\Delta_x)(\partial_t^2-b^2\Delta_x).$$

It is strictly hyperbolic with respect to $t$: for each nonzero $\xi\in\mathbb R^n$, the polynomial $(\tau^2-a^2|\xi|^2)(\tau^2-b^2|\xi|^2)$ in $\tau$, obtained from $P$ acting on $e^{i(x\cdot\xi+t\tau)}$, has four distinct real roots.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): each factor has the spatial Laplacian of the Euclidean wave equation, with the time variable scaled to allow a constant speed; the classification does not prescribe initial data.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in orthonormal spatial coordinates the Laplacian is the sum of the spatial second derivatives. The time derivative is not part of this Laplacian.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

- A page defining strict hyperbolicity with respect to $t$ for a constant-coefficient operator: its principal symbol has as many distinct real roots in $\tau$ as its order, for each nonzero $\xi$.
- A page on the symbol of a constant-coefficient differential operator in $(x,t)$, read off from its action on the plane waves $e^{i(x\cdot\xi+t\tau)}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=33), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 1.B, §1.B.2, (1.B.11), printed p. 23, for the operator. The text classifies the product as hyperbolic for distinct squared speeds and sets the coincident-speed case apart; it does not define strict hyperbolicity.
- The main result is derived here.
