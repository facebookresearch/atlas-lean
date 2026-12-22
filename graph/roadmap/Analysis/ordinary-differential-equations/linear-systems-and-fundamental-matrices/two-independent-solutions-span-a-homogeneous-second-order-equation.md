# Two independent solutions span a homogeneous second-order equation

Let $I\subseteq\mathbb R$ be a nonempty open interval and let $p,q:I\to\mathbb R$ be continuous. Suppose $u$ and $v$ are linearly independent real $C^2$ solutions on $I$ of

$$y''+p(x)y'+q(x)y=0.$$

For every real $C^2$ solution $y$ on $I$ there are constants $A,B\in\mathbb R$ such that $y=Au+Bv$ throughout $I$.

## Depends on

- [Scalar linear ordinary differential equation](duhamel-s-formula/scalar-linear-ordinary-differential-equation.md): take order two, leading coefficient one and zero right-hand side.
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): independence over $\mathbb R$ as functions on $I$.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Testing independence of solutions at one point](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/independence-of-solutions-from-one-wronskian.md): the initial values and slopes give an invertible two-by-two matrix at any one point of $I$.
- [Superposition for a homogeneous second-order equation](superposition-for-a-homogeneous-second-order-equation.md): the linear combination matching the two initial data is a solution.

## Expansion

Attach scalar initial-value uniqueness on the given interval for continuous $p,q$. Match value and slope at one point and apply uniqueness there. Do not assume coefficients extend continuously to the endpoints.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://github.com/jirilebl/diffyqs/releases/download/v6.11/diffyqs.pdf), ed. 6, version 6.11 (18 May 2026), §2.1, Theorem 2.1.3, p. 81, for spanning and Theorem 2.1.2, p. 80, for the initial value problem.
