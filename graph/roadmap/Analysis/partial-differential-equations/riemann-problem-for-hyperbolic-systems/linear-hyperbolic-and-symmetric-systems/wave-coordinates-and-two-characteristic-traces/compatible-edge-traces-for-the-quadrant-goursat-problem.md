# Compatible edge traces for the quadrant Goursat problem

On the characteristic quadrant $\xi,\eta>0$, seek a real $C^2$ function $W$ with $W_{\xi\eta}=0$, continuous on the closed quadrant. Prescribe $W(\xi,0)=g(\xi)$ and $W(0,\eta)=h(\eta)$ on the positive axes, for real functions $g,h$ continuous on $[0,\infty)$ and $C^2$ on $(0,\infty)$. The traces require $g(0)=h(0)$. For compatible data the solution is

$$W(\xi,\eta)=g(\xi)+h(\eta)-g(0).$$

These are values on the two characteristic edges, not a value and a time derivative on a noncharacteristic initial line.

## Depends on

- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Wave operator in the two linear characteristic coordinates](wave-operator-in-the-two-linear-characteristic-coordinates.md): the axes $\eta=0$ and $\xi=0$ are the two characteristic lines in the wave coordinates, and the equation is the transformed homogeneous equation.

## Proof depends on

- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): for an interior reference value $\eta_0$, the vertical slices of $W_\xi$ are constant, by the zero-derivative criterion on compact interior intervals. Hence $W(\xi,\eta)-W(\xi,\eta_0)$ is constant in $\xi$. This yields the additive representation (2.4.4). Continuity extends the rectangular increment identity to both edges, fixing the constant at the common corner value. Conversely the displayed sum has the prescribed traces and zero mixed derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=64), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4.2, Example 2.4.1, compatibility and solution, p. 54; the general separated sum for the mixed equation, (2.4.3)–(2.4.4), immediately before the example.
