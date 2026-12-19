# Monotone convergence of unsigned axis heights

**Lemma (Teschl, §7.2, proof of Theorem 7.8, p. 219; $C^1$ case).** Consider $x'=y-f(x)$, $y'=-x$ with $f:\mathbb R\to\mathbb R$ continuously differentiable and odd. Suppose that for some $\alpha>0$, $f$ is negative on $(0,\alpha)$, vanishes at $\alpha$, and is positive and nondecreasing on $(\alpha,\infty)$, with $\liminf_{x\to\infty}f(x)>0$. For $a>0$, let $h(a)>0$ be the absolute height of the first subsequent crossing of $x=0$ by the trajectory from $(0,a)$. Let $a_*>0$ be a closing height, meaning $h(a_*)=a_*$. Given $a_0>0$, follow the forward trajectory from $(0,a_0)$, counting its initial point as crossing number zero. For $n\ge1$, let $a_n$ be the absolute value of the $y$-coordinate at its $n$-th subsequent crossing of $x=0$. Then $a_{n+1}=h(a_n)$ for $n\ge0$, and the sequence $(a_n)_{n\ge0}$ converges to $a_*$, strictly increasing if $a_0<a_*$, strictly decreasing if $a_0>a_*$, and constant if $a_0=a_*$.

## Depends on

- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md)
- [Existence of an encircling periodic orbit](existence-of-an-encircling-periodic-orbit.md)

## Proof depends on

- [Finite axis hits of a right-half-plane excursion](finite-axis-hits-of-a-right-half-plane-excursion.md)
- [Energy change in a half-return](energy-change-in-a-half-return.md)
- [Strict decrease of the half-return energy change](strict-decrease-of-the-half-return-energy-change.md)
- [Continuous dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-locally-lipsc.md)

## Proof

Oddness of $f$ makes the equations $x'=y-f(x)$, $y'=-x$ invariant under $(x,y)\mapsto(-x,-y)$. Thus the finite-hit result applies to both half-planes, and the same map $h$ gives the unsigned exit height after a left excursion as after a right excursion. This gives $a_{n+1}=h(a_n)$ at every crossing. The nonintersection comparison of right excursions orders their exits strictly: a higher start on the positive axis gives a lower exit on the negative axis. Thus $h$ is strictly increasing.

For the right excursion $(x(t),y(t))$ starting at $(0,a)$, let $T$ be its first exit time. Its energy change is

$$
\Delta(a)=\frac{h(a)^2-a^2}{2}=-\int_0^T x(t)f(x(t))\,dt.
$$

Let $r$ be the starting height of the excursion that turns at $(\alpha,0)$. An excursion from $a<r$ has a higher exit than the reference excursion and lies to its left at each common $y$-level. It therefore stays in $0\le x\le\alpha$, as does the reference excursion itself. For $a\le r$ the integrand $-xf(x)$ is nonnegative throughout and positive on a nonempty part with $0<x<\alpha$, so $\Delta(a)>0$. Beyond $r$, $\Delta$ is strictly decreasing. Since $\Delta(a_*)=0$, it follows that $\Delta(a)>0$ below $a_*$ and $\Delta(a)<0$ above it.

The sign of $\Delta(a)$ is the sign of $h(a)-a$. Combining this with strict increase of $h$ gives $a<h(a)<a_*$ when $a<a_*$, and $a_*<h(a)<a$ when $a>a_*$. Thus the iterates have the asserted monotonicity and a positive limit. The first-hit map is continuous by continuous dependence and transversality: $x'=y-f(x)$ gives $x'=a>0$ at entry and $x'=-h(a)<0$ at exit because $f(0)=0$. These signs persist near the two hits for nearby initial heights, while $x$ stays positive on compact time intervals between them. Hence the first exit time and its height vary continuously. Passing to the limit in the recurrence gives a fixed point of $h$, and the sign comparison makes $a_*$ its only positive fixed point.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, (7.26) and conditions (i)–(iv), p. 216; axis symmetry and Lemma 7.7, p. 217; (7.28)–(7.31), pp. 218–219; proof of Theorem 7.8, p. 219.
