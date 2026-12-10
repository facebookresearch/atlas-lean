# Initial-label map for the inviscid Burgers equation

For the inviscid Burgers equation $u_t+u\,u_x=0$ on the line, let $g:\mathbb R\to\mathbb R$ be the velocity prescribed at time zero. Its characteristic map at time $t\in\mathbb R$ sends the initial position $a$ to

$$
\Psi_t(a)=a+t\,g(a).
$$

The line labelled by $a$ in time-space coordinates is $t\mapsto (t,\Psi_t(a))$.

## Depends on

- [Burgers flux](../../../../Physics/fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the flux of the classical equation.
- [Space-time point](spacetime-point.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §37.3, Example 37.21, equation (37.49), printed p. 806, and the definition of the map between (37.51) and (37.52), printed p. 807.
