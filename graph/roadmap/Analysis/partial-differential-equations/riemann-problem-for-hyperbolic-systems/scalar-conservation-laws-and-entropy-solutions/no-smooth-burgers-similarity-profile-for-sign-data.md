# No smooth Burgers similarity profile has the sign datum

For the inviscid Burgers equation $u_t+u u_x=0$ on $\mathbb R\times(0,\infty)$, prescribe the initial trace $-1$ for $x<0$ and $1$ for $x>0$. No positive-time classical solution of the self-similar form $u(x,t)=F(x/t)$ with $F\in C^1(\mathbb R)$ has this trace. In fact, the only globally $C^1$ profiles for this equation are constants and $F(s)=s$.

The centered rarefaction $F(s)=\max(-1,\min(s,1))$ attains the trace and is continuous. It solves the equation classically away from $x=\pm t$, but its one-sided spatial derivatives differ there. Thus it does not meet the smoothness request, even though no smoothness at $t=0$ is required.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): $C^1$ here means a continuous derivative for the profile on the whole real axis, including at any fan edge; the trace is only taken at fixed $x\ne0$.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the real one-variable chain rule at fixed $x$ and at fixed $t$ gives $u_t=-s F^\prime(s)/t$ and $u_x=F^\prime(s)/t$, where $s=x/t$. Consequently $(F(s)-s)F^\prime(s)=0$ for every $s$. At any point where $F^\prime\ne0$, continuity keeps it nonzero on an open interval, so $F(s)=s$ throughout that interval and $F^\prime=1$ there.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): $F^\prime$ takes values only in $\{0,1\}$. Continuity on the line rules out taking both, since an intermediate value such as $1/2$ would also be attained.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): if $F^\prime=0$ everywhere, $F$ is constant; if $F^\prime=1$ everywhere, the profile equation already gives $F(s)=s$ everywhere. Neither profile has the two distinct finite limits at $s\to\pm\infty$ imposed by the initial data. The clipped linear profile has these limits, but its slopes jump between $0$ and $1$ at $s=\pm1$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding a smooth positive-time self-similar solution is posed as an exercise in Chapter 3, Problem 14, printed p. 125. The classification above explains the obstruction to the requested smoothness.
