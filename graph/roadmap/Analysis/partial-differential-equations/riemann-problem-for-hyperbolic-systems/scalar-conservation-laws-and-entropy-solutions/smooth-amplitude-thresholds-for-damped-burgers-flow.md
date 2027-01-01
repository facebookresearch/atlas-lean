# Amplitude thresholds for smooth damped Burgers flow

Consider $u_t+uu_x=-u$ on the real line with $u(x,0)=A f(x)$, $A\ge0$. A smooth solution on the indicated time range, with the given smooth initial trace, exists exactly for the following amplitudes (smoothness is meant locally in space and time, with no derivative bound required to be uniform as $|t|$ tends to infinity):

| Profile $f(x)$ | Time range | Allowed $A$ |
| --- | --- | --- |
| $\cos(2x)$ | $t\ge0$ | $0\le A\le1/2$ |
| $\tanh x$ | all real $t$ | $A=0$ |
| $-\arctan(4x)$ | all real $t$ | $0\le A\le1/4$ |
| $\sinh(3x)$ | all real $t$ | $A=0$ |

The two positive upper bounds are attained.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- A page for the Picard–Lindelöf theorem with maximal solutions: a unique maximal solution exists for a continuous field locally Lipschitz in the state, and a maximal solution ending at a finite time leaves every compact subset of the domain.
- A page for the characteristics of $u_t+uu_x=-u$: along a solution of $X'=u(X,t)$ the value $u(X(t),t)$ is a constant times $e^{-t}$, so the characteristic from $(a,0)$ is $x=a+Af(a)(1-e^{-t})$.
- A page for the backward characteristic in forward time: a $C^1$ solution for $t>0$ that is continuous up to $t=0$ traces each point back to the initial line, so the characteristic map has nonvanishing $a$-derivative for every $t>0$ when $f$ is bounded.
- A page for the construction of the solution by inverting the characteristic map $(a,t)\mapsto(a+Af(a)(1-e^{-t}),t)$ when its $a$-derivative stays positive.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md) and [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md), for the smoothness of the inverse characteristic map.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md), for differentiating along characteristics.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the monotonicity of the characteristic map in $a$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=50), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 8, printed pp. 40–41, for the setting: the equation $u_t+uu_x=-u$ with initial data $Af(x)$, $A\ge0$, and the four profiles and time ranges in the table. The main result is derived here.
