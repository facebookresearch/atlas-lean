# Decaying data for the homoclinic variational equation and its adjoint

Let $f$ be a smooth autonomous vector field on $\mathbb R^2$ and let $\gamma$ be a nonconstant solution of $\dot x=f(x)$ tending to the same hyperbolic saddle $p$ as $t\to\pm\infty$. Put $A(t)=Df(\gamma(t))$.

Fix $s\in\mathbb R$. Consider the following two subspaces of the plane:

- $E(s)$ consists of the values $v(s)$ of solutions of $\dot v=A(t)v$ that tend to zero as $t\to+\infty$ and as $t\to-\infty$.
- $F(s)$ consists of the values $w(s)$ of solutions of $\dot w=-A(t)^{\mathsf T}w$ with the same two limits. Here $\mathsf T$ denotes transpose.

Then $\dim E(s)=\dim F(s)$. Both limits in each definition concern a single solution on the whole real line.

## Depends on

- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Stable set of a point](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/stable-set.md)
- [Unstable set of a point](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/unstable-set.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [One-sided decay and the tangent and normal spaces along a homoclinic orbit](one-sided-decay-and-tangent-spaces.md)
- [Fundamental matrix of a linear system](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Dimension of the orthogonal complement](../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md)

## Sources

- Ale Jan Homburg and Björn Sandstede, [*Homoclinic and Heteroclinic Bifurcations in Vector Fields*](https://bjornsandstede.com/papers/Survey_Homoclinic_Bifurcations.pdf#page=6), *Handbook of Dynamical Systems*, vol. 3, Elsevier, 2010, pp. 379–524. Numbering here follows the authors’ version of June 17, 2010: §1, (1.1), p. 4; §2.1, Hypothesis 2.1, (2.2)–(2.5) and the dimension assertion immediately following (2.5), p. 6. This is the planar case at parameter zero.
