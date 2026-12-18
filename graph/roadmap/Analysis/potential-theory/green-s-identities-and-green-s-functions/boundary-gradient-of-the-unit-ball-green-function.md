# Boundary gradient of the Green function of the unit ball

Let $B=\{z\in\mathbb R^n:|z|<1\}$ with $n\ge3$, and let $G_B$ be the Dirichlet Green function for $-\Delta$ in $B$. Write $v_n$ for the volume of $B$. Fix a pole $x$ with $0<|x|<1$. At every $y\in\partial B$ the full gradient in the second variable is

$$
 \nabla_yG_B(x,y)=-\frac{1-|x|^2}{n v_n\,|x-y|^n}\,y.
$$

Here the gradient is taken in the ambient Euclidean space, using the smooth expression near $y$, not the derivative of the zero boundary trace. The outward unit normal at $y$ is $y$; the displayed vector points inward.

## Depends on

- [Dirichlet Green's function from a harmonic correction](dirichlet-green-function.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Green's function and Poisson kernel of a ball](green-and-poisson-kernels-of-a-ball.md): set $x^*=x/|x|^2$. The image correction in the ball formula is $|x|^{2-n}\Phi(y-x^*)$. At $|y|=1$, squaring both sides gives $|x|\,|y-x^*|=|y-x|$.
- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md): differentiate both free-space terms before setting $|y|=1$. Over the common denominator $|y-x|^n$ the vector difference is $(y-x)-|x|^2(y-x^*)=(1-|x|^2)y$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.8, reflected pole and Theorem 4.40, p. 125](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=128), and [boundary partial derivatives and gradient immediately after Theorem 4.40, p. 126](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=129); [§4.4, Definition 4.16, p. 108](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=111) fixes the free-space normalization.
