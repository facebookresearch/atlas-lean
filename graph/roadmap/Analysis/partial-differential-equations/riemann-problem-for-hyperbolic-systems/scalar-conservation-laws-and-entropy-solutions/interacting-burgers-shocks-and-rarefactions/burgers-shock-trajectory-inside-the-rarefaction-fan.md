# Burgers shock trajectory inside the rarefaction fan

For Burgers flux $u^2/2$, start with state $-1$ on $(-1,0)$ and state $1$ to either side. After the stationary shock meets the fan at time $1$, its position $\xi(t)$ for $t>1$ separates the constant left state $1$ from the right trace $\xi(t)/t$. The shock obeys

$$\xi'(t)=\frac12+\frac{\xi(t)}{2t},\qquad \xi(1)=-1,\qquad \xi(t)=t-2\sqrt t.$$

The upper state is $1$ and the lowest limiting state is $1-2/\sqrt t$. Their difference tends to zero as $t\to\infty$. No point value at the jump is required to define these traces.

## Depends on

- [Integral weak solution of a scalar conservation law](../weak-solution-of-scalar-conservation-law.md)

## Proof depends on

- [A stationary Burgers shock before it meets a fan](a-stationary-burgers-shock-before-it-meets-a-fan.md): the collision time and position are the matching data; the fan provides the right trace.
- [Rankine–Hugoniot jump condition across a smooth shock curve](../rankine-hugoniot-jump-condition.md): on every compact time interval strictly after contact the flux jump divided by the state jump is the arithmetic mean of the two traces.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the derivative of $t^{-1/2}\xi(t)-\sqrt t$ vanishes. Evaluating at $t=1$ fixes the constant at $-2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=365), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.3, Example 12.1.1, (12.1.16) on p. 354 and its matched trajectory, state bounds and limiting oscillation on p. 355.
