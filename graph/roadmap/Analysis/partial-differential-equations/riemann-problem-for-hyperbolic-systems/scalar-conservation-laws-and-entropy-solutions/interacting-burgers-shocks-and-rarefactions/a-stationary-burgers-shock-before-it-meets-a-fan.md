# A stationary Burgers shock before it meets a fan

Consider $u_t+(u^2/2)_x=0$ on the real line. The initial state is $-1$ on $-1<x<0$ and $1$ on the two exterior intervals. For $0<t<1$ the solution in the four open regions is

$$u(x,t)=\begin{cases}1,&x<-1,\\-1,&-1<x<-t,\\x/t,&-t<x<t,\\1,&x>t.\end{cases}$$

The shock at $x=-1$ stays still until the left edge of the expanding fan reaches it at $(x,t)=(-1,1)$. The fan meets its neighboring states continuously at each of its two edges.

## Depends on

- [Integral weak solution of a scalar conservation law](../weak-solution-of-scalar-conservation-law.md): as $t$ decreases to zero the fan differs from the two initial states only on $(-t,t)$, giving the initial trace locally in $L^1$. In the weak formulation the shock values on the curve itself are irrelevant.

## Proof depends on

- [Classical `C¹` solution of a scalar conservation law](../is-classical-c1-solution.md): for $t>0$ the fan $x/t$ satisfies $u_t+u u_x=0$ in its open region, as do the constant states.
- [Rankine–Hugoniot jump condition across a smooth shock curve](../rankine-hugoniot-jump-condition.md): apply the jump condition locally on the stationary front: the two distinct states have the same flux. At the fan edges both state and flux traces agree.
- [Lax entropy condition for scalar conservation laws](../lax-entropy-condition-for-scalar-shocks.md): the characteristics of speeds $1$ and $-1$ impinge on the stationary jump; the increasing jump at zero is resolved by the rarefaction.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=364), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.3, Example 12.1.1, (12.1.14)–(12.1.16), p. 354, and its diagrams and matching condition on p. 355; §12.1.1, rarefaction formula and flux jump (12.1.5)–(12.1.8), pp. 351–352.
