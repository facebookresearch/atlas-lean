# Reconstruction along classical Burgers characteristics

Let $g:\mathbb R\to\mathbb R$ be the initial velocity and let $I$ be an open time interval containing $0$. Suppose a real-valued $C^1$ function $u$ on $I\times\mathbb R$ satisfies

$$
u_t+u\,u_x=0,\qquad u(0,x)=g(x).
$$

For each initial label $a\in\mathbb R$, let $\Psi_t(a)=a+t\,g(a)$. Then for every $t\in I$,

$$
u(t,\Psi_t(a))=g(a).
$$

At fixed $t$, if the restriction of $\Psi_t$ to a set of labels $A$ has inverse $h:\Psi_t(A)\to A$, then $u(t,x)=g(h(x))$ for $x\in\Psi_t(A)$.

## Depends on

- [Burgers flux](../../../../Physics/fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the flux of the classical equation.
- [Initial-label map for the inviscid Burgers equation](initial-label-map-for-inviscid-burgers.md)
- [Space-time point](spacetime-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Expansion

Attach the graph-invariance lemma for an existing classical solution (Driver, §37.3, Lemma 37.17, p. 803), as used for the explicit characteristic system (37.50)–(37.51) on p. 807.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §37.3, Example 37.21, equations (37.49)–(37.52), printed pp. 806–807 (characteristic equations and reconstruction where the inverse exists).
