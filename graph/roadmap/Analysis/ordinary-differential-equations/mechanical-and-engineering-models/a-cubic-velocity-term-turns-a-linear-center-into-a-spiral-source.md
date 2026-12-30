# A cubic velocity term turns a linear center into a spiral source

Consider the real planar oscillator

$$
 x'=y,\qquad y'=-x+y^3.
$$

Its only equilibrium is $(0,0)$. The linearization there has matrix

$$
 \begin{pmatrix}0&1\\-1&0\end{pmatrix}
$$

and eigenvalues $i$ and $-i$. The nonconstant linearized trajectories are circles about the origin. The nonlinear equilibrium is an unstable spiral source: nonstationary trajectories near it spiral with strictly increasing distance in forward time. In particular, some $\varepsilon>0$ works for every $\delta>0$: an initial point within $\delta$ of zero gives a trajectory that subsequently leaves the $\varepsilon$-neighborhood.

## Depends on

- [The Euclidean plane](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Jacobian matrix](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Characteristic roots of a planar linear system](../linear-systems-and-fundamental-matrices/is-char-root.md)
- [Types of a planar linearization](../linear-systems-and-fundamental-matrices/linear-type.md): center refers to the linearized system, not the nonlinear one.

## Proof depends on

- [Entries of the Jacobian matrix are partial derivatives](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-apply.md): differentiating the cubic term gives the lower-right entry $3y^2$; the trace vanishes at the origin and the determinant is one.
- [Squared distance is nondecreasing for the cubic velocity oscillator](squared-distance-is-nondecreasing-for-the-cubic-velocity-oscillator.md)

## Expansion


The squared-distance lemma establishes radial nondecrease. To complete the spiral-source argument, rule out constant radius on any time interval of a nonstationary trajectory, establish local winding, and prove that trajectories starting arbitrarily close to the origin leave a fixed neighborhood.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§8.2.3, Example 8.2.3, p. 360](https://www.jirka.org/diffyqs/diffyqs.pdf#page=360) (system and Jacobian); [Figure 8.5 and its caption, p. 361](https://www.jirka.org/diffyqs/diffyqs.pdf#page=361) (nonlinear spiral source). See §8.2, p. 357, for instability; Exercise 8.2.5, p. 363, for increasing distance; and §8.4, p. 375, for the linear circles.
