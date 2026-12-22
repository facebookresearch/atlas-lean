# Forward and backward Cauchy traces for transport along cubic characteristics

For $f\in C^2(\mathbb R)$ consider $(x^2-1)u_t+u_x=0$ with $u(x,0)=f(x)$. Set $F(x)=x^3/3-x$. For $-2/3<s<2/3$, write $r_1(s)<r_2(s)<r_3(s)$ for the three roots of $F(r)=s$. Seek a solution continuous on the closed time half-plane and $C^1$ in its interior.

- On $t>0$ there is a solution exactly when $f(r_1(s))=f(r_2(s))$ for every such $s$.
- On $t<0$ there is a solution exactly when $f(r_2(s))=f(r_3(s))$ for every such $s$.

Each solution, when it exists, is unique throughout its half-plane. Given $(x,t)$, let $s=F(x)-t$. For positive time take the component of $\{r:F(r)>s\}$ containing $x$ and set $u(x,t)$ equal to $f$ at its left endpoint. For negative time use the right endpoint of the component of $\{r:F(r)<s\}$ containing $x$. These selected endpoints are always finite. On the whole plane a $C^1$ solution exists exactly when both conditions hold and then it is $u(x,t)=H(F(x)-t)$ with $H(F(r))=f(r)$.

## Depends on

- [Scalar Cauchy data on a coordinate hyperplane](scalar-cauchy-data-on-a-coordinate-hyperplane.md): the prescribed data here are only the value trace on the line $t=0$.
- [Noncharacteristic hypersurface for a linear system](noncharacteristic-hypersurface-for-a-linear-system.md): the normal coefficient at the initial line is $x^2-1$. Its vanishing at $x=\pm1$ prevents a single global transverse inversion of the trace.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): along each curve $t=F(x)-s$ the derivative in $x$ is $u_x+(x^2-1)u_t=0$. Thus values are constant on each connected characteristic arc in the chosen half-plane. Because $F$ increases up to $x=-1$, decreases to $x=1$, and then increases without bound, for a three-root level the forward arcs project to $(r_1,r_2)$ and $(r_3,\infty)$, whereas the backward arcs project to $(-\infty,r_1)$ and $(r_2,r_3)$. Taking traces at finite endpoints forces exactly the pair equalities stated. Off the three-root range each horizontal level has one crossing, apart from the limiting double roots. Every arc touches the initial line, so no further arbitrary data can be supplied.
- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md): on simple root branches the endpoint prescription is a differentiable function of $s$ with derivative $f^\prime(r)/(r^2-1)$. Consider positive time. At the lower critical level $s=-2/3$, the roots $r_2,r_3$ coalesce at $1$ while $r_1=-2$ is simple. On the rightmost arc the prescription changes from the $r_1$ branch below this level to $r_3$ above it. Forward compatibility on the $r_2$ branch gives $f(1)=f(-2)$ and $f^\prime(r_2)=f^\prime(r_1)(r_2^2-1)/(r_1^2-1)$, hence $f^\prime(1)=0$. Since $f$ is $C^2$, the derivative ratio tends to $f^{\prime\prime}(1)/2$ from either side of $x=1$; by the same identity this equals $f^\prime(-2)/3$. Both value and first derivative therefore match across the interior critical level. At $s=2/3$ the bounded forward arc collapses to the single boundary point $x=-1$, where continuity follows from the merging roots; the remaining branch has a simple root. These observations give an interior $C^1$ solution satisfying the initial trace also at tangencies. Reflecting $(x,t)$ to $(-x,-t)$ proves the backward statement. If both pair equalities hold, $f$ is constant on every fiber, including the critical fibers by continuity. Each level, even a critical one, has at least one simple real preimage. Local inversion at that preimage makes $H$ differentiable with continuous derivative everywhere.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=48), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.1, Problem 1(a)–(c), printed p. 38, final equation in part (a). The general solution, the conditions on the initial trace and the uniqueness regions for positive and negative time are posed as an exercise in Problem 1. The characteristic description is §2.1, (2.1.1)–(2.1.2), pp. 27–28. The $C^2$ data assumption here controls the differentiability of the solution where inverse branches meet.
