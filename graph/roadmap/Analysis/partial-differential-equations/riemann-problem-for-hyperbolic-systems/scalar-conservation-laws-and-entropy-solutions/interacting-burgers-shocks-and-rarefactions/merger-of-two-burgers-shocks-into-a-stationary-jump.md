# Merger of two Burgers shocks into a stationary jump

For $u_t+(u^2/2)_x=0$ on the line, take consecutive initial states $2,0,-2$ separated at $x=-1$ and $x=1$. For $0<t<1$, the states remain $2,0,-2$ on the open intervals cut out by $x=-1+t$ and $x=1-t$. The shocks collide at $x=0$ when $t=1$. For $t>1$ there is a single stationary shock, with state $2$ for $x<0$ and state $-2$ for $x>0$.

## Depends on

- [Integral weak solution of a scalar conservation law](../weak-solution-of-scalar-conservation-law.md): at $t=1$ the incoming and outgoing profiles have the same local $L^1$ trace: the middle interval shrinks to length zero. Splitting the test integral at that time cancels the time-face terms. Similarly, the initial fronts move only over intervals of length tending to zero, giving the required initial trace.

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](../rankine-hugoniot-jump-condition.md): the ordered pairs $(2,0)$ and $(0,-2)$ give speeds $1$ and $-1$. For $(2,-2)$ the two fluxes are equal and the speed is zero. Use the condition on each open front, not as a smooth-front theorem at the collision point.
- [Lax entropy condition for scalar conservation laws](../lax-entropy-condition-for-scalar-shocks.md): each shock has larger left than right state, and its speed is strictly between the characteristic speeds on its two sides.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=365), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.3, Example 12.1.2, (12.1.17)–(12.1.19) and collision diagram, pp. 355–356; flux jump condition (12.1.8), p. 352.
