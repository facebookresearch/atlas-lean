# A stationary Burgers shock before it meets a fan

Consider $u_t+(u^2/2)_x=0$ on the real line. The initial state is $-1$ on $-1<x<0$ and $1$ on the two exterior intervals. For $0<t<1$ define the profile by the following values in the four open regions:

$$u(x,t)=\begin{cases}1,&x<-1,\\-1,&-1<x<-t,\\x/t,&-t<x<t,\\1,&x>t.\end{cases}$$

This profile is a bounded integral weak solution with the stated initial datum on $\mathbb R\times(0,1)$; the jump is Lax-admissible since its speed $0$ lies between the characteristic speeds $1$ and $-1$. The shock at $x=-1$ stays still until the left edge of the expanding fan reaches it at $(x,t)=(-1,1)$. The fan meets its neighboring states continuously at each of its two edges.

## Depends on

- [Burgers flux](../../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the conserved flux is $F(u)=u^2/2$, while the characteristic speed is $F'(u)=u$.
- [Integral weak solution of a scalar conservation law](../weak-solution-of-scalar-conservation-law.md): the profile represents a bounded weak solution; values on the interface curves themselves do not enter the test integral.

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](../rankine-hugoniot-jump-condition.md): the constant states and the smooth fan solve the PDE in their open regions: for $u=x/t$, $u_t=-x/t^2$ and $u u_x=x/t^2$. On a strip strictly inside $0<t<1$, split the test integral along each interface. Both state and flux agree at $x=\pm t$, and the distinct states $1,-1$ have equal flux at $x=-1$. These cancellations give the weak identity; the fan differs from the initial profile only on $(-t,t)$, so boundedness gives the local $L^1$ initial trace.
- [Lax entropy condition for scalar conservation laws](../lax-entropy-condition-for-scalar-shocks.md): the decreasing jump has $1>0>-1$ on its two sides and is admissible. The increasing jump at zero gives the centered fan of (12.1.5), not an admissible upward shock. Its left edge $x=-t$ first reaches $x=-1$ at $t=1$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=364), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.3, Example 12.1.1, (12.1.14)–(12.1.16), p. 354, and the matching condition $\xi(1)=-1$ in the text on p. 355; §12.1.1, rarefaction formula and flux jump (12.1.5)–(12.1.8), pp. 351–352.
