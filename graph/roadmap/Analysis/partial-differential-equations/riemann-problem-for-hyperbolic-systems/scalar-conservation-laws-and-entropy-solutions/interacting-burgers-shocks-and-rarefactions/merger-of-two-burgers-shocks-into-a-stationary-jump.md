# Merger of two Burgers shocks into a stationary jump

For $u_t+(u^2/2)_x=0$ on the line, take consecutive initial states $2,0,-2$ separated at $x=-1$ and $x=1$. For $0<t<1$, the states remain $2,0,-2$ on the open intervals cut out by $x=-1+t$ and $x=1-t$. The shocks collide at $x=0$ when $t=1$. For $t>1$ there is a single stationary shock, with state $2$ for $x<0$ and state $-2$ for $x>0$.

Splicing these profiles at time one gives a bounded integral weak solution with the indicated initial data on $\mathbb R\times(0,T)$ for each $T>1$. Both incoming jumps and the stationary outgoing jump satisfy the Lax inequalities.

## Depends on

- [Burgers flux](../../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the conserved flux is $F(u)=u^2/2$, while the characteristic speed is $F'(u)=u$.
- [Integral weak solution of a scalar conservation law](../weak-solution-of-scalar-conservation-law.md): the bounded piecewise constant profile is understood through its test integrals, independent of values assigned on the fronts.

## Proof depends on

- [Rankine-Hugoniot speed for Burgers' equation](../../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-rankine-hugoniot-iff.md): the successive pairs $(2,0)$ and $(0,-2)$ give speeds $1,-1$. After they meet, $(2,-2)$ gives speed zero.
- [Rankine–Hugoniot jump condition across a smooth shock curve](../rankine-hugoniot-jump-condition.md): check the weak balance separately on each open front and split the test integral at $t=1$. The middle interval has length $2(1-t)$ before collision, so the two time slabs have the same local $L^1$ trace and their time-boundary terms cancel. The incoming fronts likewise give the prescribed trace at $t=0$. No smooth-front theorem is being applied at the junction itself.
- [Lax entropy condition for scalar conservation laws](../lax-entropy-condition-for-scalar-shocks.md): each of the three jumps has strictly decreasing states, with speed strictly between them.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=365), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.3, Example 12.1.2, (12.1.17)–(12.1.19) and the sentence specifying the collision at $(0,1)$ immediately before (12.1.19), pp. 355–356; flux jump condition (12.1.8), p. 352.
