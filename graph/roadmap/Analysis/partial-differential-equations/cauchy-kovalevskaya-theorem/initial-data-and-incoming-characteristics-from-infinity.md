# Transport from spatial infinity for a quadratic velocity field

For real $C^1$ data $u(x,0)=f(x)$ on the whole real line consider $u_t+(1+x^2)u_x=0$. Set $a=\pi/2$ and $s=\arctan x-t$. On the whole plane the real $C^1$ solutions are exactly $u(x,t)=F(s)$ with $F\in C^1(\mathbb R)$ extending $h(s)=f(\tan s)$ from $(-a,a)$.

On the entire forward half-plane, including its initial line, a $C^1$ solution exists if and only if both $f(x)$ and $(1+x^2)f'(x)$ have finite limits at $-\infty$. On the entire backward half-plane the same criterion holds at $+\infty$ instead. For a whole-plane solution both endpoint conditions are needed.

Assuming existence, values are uniquely determined at precisely the points with $s\ge-a$ for $t\ge0$ and with $s\le a$ for $t\le0$. Where $|s|<a$ the value is $f(\tan s)$; at the incoming threshold it is the corresponding one-sided limit. Beyond that threshold, initial data alone do not determine the solution.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): classical solutions and first derivatives are continuous up to the initial line when working on a half-plane.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): with $z=\arctan x\in(-a,a)$, $W(z,t)=u(\tan z,t)$ solves $W_t+W_z=0$ since $(\tan z)^\prime=1+\tan^2 z$. On each straight line $z-t=s$ the allowed times form an interval, and the derivative of $W(s+t,t)$ vanishes. Thus its constant value is $F(s)$, locally $C^1$ by taking a fixed-time slice through any interior point on the line. Conversely such a profile gives the PDE by the chain rule. The available labels are $(-\infty,a)$ forward, $(-a,\infty)$ backward, and all of $\mathbb R$ for both time directions; initially only $(-a,a)$ is sampled.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): at an endpoint reached by finite-time labels outside the initial interval, a $C^1$ extension must match finite limits of $h$ and $h^\prime=(1+\tan^2 s)f^\prime(\tan s)$. Conversely, set $h$ at that endpoint to its value limit. The mean value theorem on intervals from the endpoint shows that the one-sided difference quotient tends to the derivative limit. Extending affinely with that slope gives a $C^1$ profile across the endpoint. The two ends can be extended independently when both are needed. The threshold values are forced by continuity; at any exterior label, adding a smooth bump supported in that exterior and nonzero at the label preserves the data but changes the value.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=48), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 1(a–c), printed p. 38. Finding the characteristics, conditions for existence and region of determination is posed as an exercise in these parts. This page solves the listed equation with coefficient $1+x^2$ multiplying $u_x$, in the classical $C^1$ class.
