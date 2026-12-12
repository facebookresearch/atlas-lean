# Amplitude thresholds for smooth damped Burgers flow

Consider $u_t+uu_x=-u$ on the real line with $u(x,0)=A f(x)$, $A\ge0$. A smooth solution on the indicated time range, with the given smooth initial trace, exists exactly for the following amplitudes:

| Profile $f(x)$ | Time range | Allowed $A$ |
| --- | --- | --- |
| $\cos(2x)$ | $t\ge0$ | $0\le A\le1/2$ |
| $\tanh x$ | all real $t$ | $A=0$ |
| $-\arctan(4x)$ | all real $t$ | $0\le A\le1/4$ |
| $\sinh(3x)$ | all real $t$ | $A=0$ |

The two positive upper bounds are attained: a derivative of the characteristic map tending to zero only at infinite time does not obstruct smoothness at finite time.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness is local in space and time; no uniform derivative bound as time tends to infinity is required.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): for fixed initial label $a$, put $V=Ae^{-t}f(a)$ and $X=a+A(1-e^{-t})f(a)$, so $X_t=V$ and $V_t=-V$. Any smooth solution satisfies $u(X,t)=V$: the difference $w=u(X,t)-V$ has $w(0)=0$ and, by the chain rule and the PDE, $w_t=-(1+u_x(X,t))w$. Multiplication by the integrating factor $\exp(\int_0^t(1+u_x(X(a,\tau),\tau))\,d\tau)$ gives $w=0$ throughout each finite interval. Differentiating in $a$ gives $u_x(X,t)J=Ae^{-t}f^\prime(a)$ with $J=1+A(1-e^{-t})f^\prime(a)$. Wherever $J=0$ at finite time the right side is nonzero, a contradiction.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/implicit-function-theorem.md): when $f$ is bounded and $J>0$ for every $a$ at a given time, $X$ is strictly increasing and onto the line: it differs from $a$ by a bounded quantity. Its inverse label $a(x,t)$ is smooth locally also in $t$ by the implicit function theorem at each point. Then $a_t+u a_x=0$ because $X_t=Ae^{-t}f(a)=u$, and $u=Ae^{-t}f(a(x,t))$ verifies the PDE and initial data. For $A=0$ the solution is simply zero, including for unbounded $f$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): write $s=1-e^{-t}$. For forward time $0\le s<1$ and the minimum slope of $\cos(2x)$ is $-2$, attained. Hence $1+As f^\prime>0$ for all finite forward times exactly up to $A=1/2$; above that bound it vanishes at $s=1/(2A)$. For all real times $s$ ranges over $(-\infty,1)$. The arctangent profile has slopes in $[-4,0)$ with minimum attained at zero: negative $s$ causes no loss and positive $s$ allows exactly $A\le1/4$. For either increasing profile the slope at zero is positive (one for $\tanh$, three for $\sinh(3x)$), so any $A>0$ yields $J(0,t)=0$ at $s=-1/(Af^\prime(0))$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=50), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 8, printed pp. 40–41. Finding the largest amplitude on each of the four specified strips is posed as an exercise in Problem 8. The characteristic calculation above treats the endpoint amplitudes explicitly.
