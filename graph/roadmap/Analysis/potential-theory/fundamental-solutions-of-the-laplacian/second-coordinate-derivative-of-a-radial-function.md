# Second coordinate derivative of a radial function

Let $n\ge 1$ be an integer, let $F:(0,\infty)\to\mathbb R$ be of class $C^2$, and put $u(x)=F(|x|)$ on $\mathbb R^n\setminus\{0\}$. For $x\ne 0$, write $r=|x|$. For each $j\in\{1,\dots,n\}$,

$$
\partial_j^2u(x)=F''(r)\frac{x_j^2}{r^2}
+F'(r)\left(\frac{1}{r}-\frac{x_j^2}{r^3}\right).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Radial functions on $\mathbb{R}^n$](../../function-spaces/radial-sobolev-embedding/is-radial.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [First coordinate derivative of a radial function](first-coordinate-derivative-of-a-radial-function.md)
- [Partial derivative as the derivative of a coordinate slice](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-spec.md)
- [Derivative of the norm along a curve](../../hilbert-spaces/derivatives-of-the-norm/norm-3.md): the affine slice $t\mapsto x+te_j$ has derivative $e_j$ and is nonzero at $t=0$.
- [Derivative of the norm in a real space applied to a vector](../../hilbert-spaces/derivatives-of-the-norm/fderiv-norm-apply-real.md)
- [Partial derivative as a Fréchet derivative](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-eq-fderiv-apply.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of a product of functions with values in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of a quotient over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-quotient-over-normed-fields.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025 (PDF of 5 October 2025), [§4.4, printed p. 107](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110): the second derivative in a single coordinate direction away from the origin.
