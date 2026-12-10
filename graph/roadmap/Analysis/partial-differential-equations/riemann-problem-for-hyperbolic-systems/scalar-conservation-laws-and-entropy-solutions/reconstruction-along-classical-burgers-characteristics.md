# Reconstruction along classical Burgers characteristics

Let $I$ be an open time interval containing $0$. Suppose a real-valued $C^1$ function $u$ on $I\times\mathbb R$ satisfies

$$
u_t+u\,u_x=0,\qquad u(0,x)=g(x).
$$

For each initial label $a\in\mathbb R$, let $\Psi_t(a)=a+t\,g(a)$. Then for every $t\in I$,

$$
u(t,\Psi_t(a))=g(a).
$$

Where the map from labels to positions has an inverse, the velocity is therefore $u(t,x)=g(\Psi_t^{-1}(x))$.

## Depends on

- [Initial-label map for the inviscid Burgers equation](initial-label-map-for-inviscid-burgers.md)
- [Space-time point](spacetime-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Expansion

Attach the invariance of a classical solution’s graph under the characteristic equations used in Driver, §37.3, Lemma 37.17 and Proposition 37.18, pp. 803–805.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §37.3, Example 37.21, equations (37.49)–(37.52), printed pp. 806–807 (characteristic equations and reconstruction where the inverse exists).
