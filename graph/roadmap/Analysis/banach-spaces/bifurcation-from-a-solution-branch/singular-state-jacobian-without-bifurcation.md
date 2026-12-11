# A singular state Jacobian without bifurcation

For $\mu\in\mathbb R$, consider the equations for a state $(x,y)\in\mathbb R^2$:

$$
y^3-\mu x=0,\qquad x^3+\mu y=0.
$$

The origin is a solution at every parameter. There the Jacobian in $(x,y)$ is singular exactly when $\mu=0$, at which point its kernel has dimension two. Nevertheless the origin is the only real solution for every $\mu$, so zero is not a bifurcation point from the zero branch.

To eliminate the parameter, multiply the first equation by $y$ and the second by $x$ and add. This gives $x^4+y^4=0$; both summands are nonnegative and each vanishes only at zero.

## Depends on

- [Bifurcation point of a parametrized zero set](bifurcation-point-of-a-parametrized-zero-set.md)
- [Jacobian matrix](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [The Jacobian is the matrix of the derivative](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-eq-to-matrix-fderiv.md): in the state variables the derivative at the origin has matrix $\operatorname{diag}(-\mu,\mu)$. It is invertible for $\mu\ne0$ and is the zero map otherwise.
- [Bifurcation point of a parametrized zero set](bifurcation-point-of-a-parametrized-zero-set.md): uniqueness of the zero state rules out every off-branch sequence.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=22), §13.4, Example 13.25, printed pp. 399–400.

## Related topics

- [Bifurcation requires a singular state derivative](bifurcation-requires-a-singular-state-derivative.md): singularity is necessary, not sufficient.
- [Pitchfork bifurcation normal form](../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/pitchfork-bifurcation-normal-form.md): a contrasting setting with nontrivial branches; compare the scalar Example 13.24, p. 399.
