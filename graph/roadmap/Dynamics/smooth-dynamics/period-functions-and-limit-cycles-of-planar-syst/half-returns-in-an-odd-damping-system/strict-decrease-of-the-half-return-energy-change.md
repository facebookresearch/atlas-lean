# Strict decrease of the half-return energy change

**Lemma (Teschl, §7.2, (7.28)–(7.31) and the paragraph preceding Theorem 7.8, pp. 218–219; $C^1$ case).** Consider $x'=y-f(x)$, $y'=-x$. Suppose $f:\mathbb R\to\mathbb R$ is continuously differentiable and odd, and for some $\alpha>0$ it is negative on $(0,\alpha)$, vanishes at $\alpha$, and is positive and nondecreasing on $(\alpha,\infty)$, with $\liminf_{x\to\infty}f(x)>0$. Let $r>0$ be the starting height on the positive vertical axis whose right-half-plane excursion turns at $(\alpha,0)$. For $a>0$, write $(0,-h(a))$ for the first point where the excursion from $(0,a)$ hits the negative vertical axis. The change in energy $W(x,y)=(x^2+y^2)/2$ over the excursion is

$$
\Delta(a)=\frac{h(a)^2-a^2}{2}.
$$

Then $\Delta$ is strictly decreasing on $(r,\infty)$.

## Depends on

- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md)
- [Energy change in a half-return](energy-change-in-a-half-return.md)

## Proof depends on

- [Crossing the nullcline in the right half-plane](crossing-the-nullcline-in-the-right-half-plane.md)
- [Finite axis hits of a right-half-plane excursion](finite-axis-hits-of-a-right-half-plane-excursion.md)

## Proof

The finite backward axis hit from $(\alpha,0)$ supplies the reference height $r$. Since $y'=-x<0$ in the right half-plane, write $x_a(y)$ for the horizontal coordinate of the excursion from $(0,a)$ at height $y$. For $a_1<a_2$, the excursion from $a_2$ is already at positive $x$ when $y=a_1$. Local uniqueness prevents the two arcs from meeting, so $x_{a_2}(y)>x_{a_1}(y)$ at every common interior height. The excursion from $a_2$ must exit lower: an earlier exit in decreasing $y$ would reverse this order, and an equal exit would be a common point.

In particular, if $a>r$, then $x_a(0)>\alpha$. The excursion turns only once, at its crossing of $y=f(x)$, so it crosses $x=\alpha$ once on the outgoing branch and once on the incoming branch. Let $t_1<t_2$ be those crossing times and $y_1=y(t_1)$, $y_2=y(t_2)$ their heights. Write $y_{\mathrm{out}}(x)$ and $y_{\mathrm{in}}(x)$ for the heights on the outgoing and incoming branches of this excursion. Along the trajectory $(x(t),y(t))$ from $(0,a)$ to its first exit at time $T$, differentiation gives $dW/dt=-xf(x)$, hence

$$
\Delta(a)=-\int_0^T x(t)f(x(t))\,dt.
$$

Split the integral at $t_1$ and $t_2$. Use $x'=y-f(x)$ on the two inner branches and $y'=-x$ on the outer portion to obtain

$$
\begin{aligned}
\Delta_{\mathrm{out}}(a)&=\int_0^\alpha\frac{-xf(x)}{y_{\mathrm{out}}(x)-f(x)}\,dx,\\
\Delta_{\mathrm{outer}}(a)&=-\int_{y_2}^{y_1}f(x_a(y))\,dy,\\
\Delta_{\mathrm{in}}(a)&=\int_0^\alpha\frac{-xf(x)}{f(x)-y_{\mathrm{in}}(x)}\,dx.
\end{aligned}
$$

For $a_2>a_1>r$, at a fixed $0<x<\alpha$ the outgoing branch from $a_2$ lies higher and the incoming branch lies lower than the corresponding branches from $a_1$: the order at the axis cannot reverse without an intersection. Both positive denominators in the inner integrals therefore increase, while the common numerator $-xf(x)$ is positive on $(0,\alpha)$. Both inner contributions strictly decrease.

The interval of $y$-values with $x\ge\alpha$ for $a_2$ contains the corresponding interval for $a_1$, since $x_{a_2}(y)>x_{a_1}(y)$ at each of those heights. On the smaller interval, $f(x_{a_2}(y))\ge f(x_{a_1}(y))$ by nondecrease of $f$ beyond $\alpha$. On the extra part of the interval, $f(x_{a_2}(y))\ge0$. With its minus sign, the outer contribution cannot increase. Summing the three contributions gives strict decrease of $\Delta$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=229), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, (7.26)–(7.27) and conditions (i)–(iv), p. 216; Lemmas 7.6–7.7, p. 217; (7.28)–(7.31) and the comparison immediately before Theorem 7.8, pp. 218–219.
