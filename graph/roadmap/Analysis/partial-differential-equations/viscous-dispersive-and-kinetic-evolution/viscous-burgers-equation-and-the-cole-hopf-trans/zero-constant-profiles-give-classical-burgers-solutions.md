# A $C^2$ solution of the zero-constant profile equation gives a classical viscous Burgers solution $t^{-1/2}\phi(x/\sqrt t)$ at positive times

**Lemma.** Let $\phi:\mathbb R\to\mathbb R$ be twice continuously differentiable with

$$
\phi'(\xi)+\tfrac12\xi\phi(\xi)-\tfrac12\phi(\xi)^2=0\qquad(\xi\in\mathbb R).
$$

Then $u(x,t)=t^{-1/2}\phi(xt^{-1/2})$ is twice continuously differentiable on $\mathbb R\times(0,\infty)$ and satisfies $u_t+uu_x=u_{xx}$ at every $x\in\mathbb R$ and $t>0$.

For comparison, the [Profile equation for a viscous Burgers dilation](profile-equation-for-a-viscous-burgers-dilation.md) goes the other way, from a dilation-invariant solution to its profile equation.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md), for differentiating $\phi(xt^{-1/2})$ in $x$ and in $t$.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md), for differentiating the product $t^{-1/2}\phi(xt^{-1/2})$.
- The derivative of $t\mapsto t^{-1/2}$ at $t>0$ is $-\tfrac12t^{-3/2}$ (plain text).
- [Composition of continuously differentiable maps on sets](../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md) and [Scalar multiplication of continuously differentiable maps on sets](../../../calculus-in-normed-spaces/smooth-maps/scalar-multiplication-on-sets.md), for $u$ being $C^2$ on $\mathbb R\times(0,\infty)$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
