# Dilation and saddle transport on the punctured plane

Consider real $C^1$ solutions on $\mathbb R^2\setminus\{(0,0)\}$. Changing the sign of one coefficient gives two different criteria for continuity at the missing point.

- For $xu_x+yu_y=0$, all solutions are $u(r\cos\theta,r\sin\theta)=g(\theta)$, $r>0$, for $2\pi$-periodic $g\in C^1(\mathbb R)$. A continuous extension to the origin exists exactly when $g$ is constant.
- For $xu_x-yu_y=0$, choose $F_+,F_-\in C^1(\mathbb R)$ with $F_+(0)=F_-(0)=a$ and $F_+^\prime(0)=F_-^\prime(0)$. Set $u(x,y)=F_+(xy)$ when $x>0$, $u(x,y)=F_-(xy)$ when $x<0$, and $u(0,y)=a$ for $y\ne0$. These are exactly the solutions. Every such solution has the continuous extension $u(0,0)=a$.

The two saddle profiles need not be identical away from zero.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the first derivatives are required to be continuous across each nonzero part of an axis, not only inside the four open quadrants.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): for the first equation differentiate $u(e^t x,e^t y)$, and for the second differentiate $u(e^t x,e^{-t}y)$. The respective PDE makes the derivative zero along the entire path. In the first case each orbit is a ray and meets the unit circle once; the trace there gives the stated periodic profile. Conversely a periodic $C^1$ angle profile is $C^1$ in each local polar chart and is constant on rays. Approaching the origin on each ray forces the same value of $g$ if a limit exists.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): constancy on the saddle paths follows from their vanishing derivative on every finite time interval. Each path with $x\ne0$ meets $x=1$ or $x=-1$ exactly once, without changing $s=xy$. Thus $F_+(s)=u(1,s)$ and $F_-(s)=u(-1,-s)$ are $C^1$. Continuity across $x=0$ at $y=1$ forces the two values at zero to coincide, and the one-sided $x$ derivatives there give equality of the two slopes at zero. For any $y\ne0$ the value at $(0,y)$ is then forced by continuity. Conversely, in either open half-plane the gradient is $(yF_\pm^\prime(xy),xF_\pm^\prime(xy))$. At $(0,y)$ the difference quotient in $x$ tends to the common slope times $y$ and the derivative in $y$ is zero. These derivatives are continuous there, and the PDE follows on both half-planes and the axis. Finally $xy\to0$ at the origin, so both profiles tend to $a$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=49), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 2(a), printed p. 39. Finding the general solutions of the two displayed equations on the punctured plane and deciding continuity at the origin is posed as an exercise in part (a). The proof uses characteristic curves as introduced in (2.1.1)–(2.1.2), p. 27.
