# Burgers shock trajectory inside the rarefaction fan

For Burgers flux $u^2/2$, start with state $-1$ on $(-1,0)$ and state $1$ to either side. After the stationary shock meets the fan at time $1$, its position $\xi(t)$ for $t>1$ separates the constant left state $1$ from the right trace $\xi(t)/t$. The shock obeys

$$\xi'(t)=\frac12+\frac{\xi(t)}{2t},\qquad \xi(1)=-1,\qquad \xi(t)=t-2\sqrt t.$$

For $t>1$ the profile is $1$ to the left of $\xi(t)$, $x/t$ between $\xi(t)$ and $t$, and $1$ to the right of $t$. Gluing to the preinteraction profile gives a bounded integral weak solution with the original data on $\mathbb R\times(0,T)$ for each $T>1$, with a Lax-admissible shock. The upper state is $1$ and the lowest limiting state is $1-2/\sqrt t$. Their difference tends to zero as $t\to\infty$. No point value at the jump is required to define these traces.

## Depends on

- [Burgers flux](../../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the conserved flux is $F(u)=u^2/2$, while the characteristic speed is $F'(u)=u$.
- [Integral weak solution of a scalar conservation law](../weak-solution-of-scalar-conservation-law.md)

## Proof depends on

- [A stationary Burgers shock before it meets a fan](a-stationary-burgers-shock-before-it-meets-a-fan.md): the collision time and position are the matching data; the fan provides the right trace.
- [Rankine–Hugoniot jump condition across a smooth shock curve](../rankine-hugoniot-jump-condition.md): on each compact time interval strictly after contact, use the left state $1$ and right fan trace $\xi(t)/t$ in the jump balance.
- [Rankine-Hugoniot speed for Burgers' equation](../../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-rankine-hugoniot-iff.md): for distinct traces the speed is their arithmetic mean. This yields the displayed ODE. The stated trajectory satisfies $-t<\xi(t)<t$ for $t>1$, so the right trace is indeed in the fan and strictly less than the left state.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): on each $[a,b]\subset(1,\infty)$ the derivative of $t^{-1/2}\xi(t)-\sqrt t$ is zero, so this expression is constant for $t>1$. Taking $t\downarrow1$ and using the continuous matching value $\xi(1)=-1$ fixes the constant at $-2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=365), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.3, Example 12.1.1, (12.1.16) on p. 354 and its matched trajectory, state bounds and limiting oscillation on p. 355.
