# Exponential bursts: L1 convergence of densities

This page concerns the piecewise deterministic Markov process (PDMP) for a gene product that decays deterministically and is produced in random bursts, when burst sizes are exponential and independent of the current amount. It asks under which integrability conditions, and to which explicit density, the law of the amount converges from every initial density.

**Model.** The amount $Y(t)>0$ of a gene product decays deterministically by $\dot y=-\gamma(y)$ and jumps up at random times with state-dependent intensity $\varphi(y)$; at a jump from $y$ a burst of size $e$ is added with density $h(\cdot,y)$, $\int_0^\infty h(x,y)\,dx=1$, where $h\ge0$ is measurable. Densities $u(t,x)$ evolve by

$$\partial_t u=\partial_x\big(\gamma(x)u\big)-\varphi(x)u+\int_0^x\varphi(y)\,u(t,y)\,h(x-y,y)\,dy .$$

Assume $\gamma$ is continuous and positive on $(0,\infty)$, $\varphi\ge0$ with $\varphi/\gamma$ locally integrable, and for some $\delta>0$

$$\int_0^\delta\frac{dx}{\gamma(x)}=\infty,\qquad \int_0^\delta\frac{\varphi(x)}{\gamma(x)}\,dx=\infty .$$

**Semigroup.** Let $t_1<t_2<\dots$ be the jump times of the minimal process $Y$, $t_\infty=\lim_{k\to\infty}t_k$ its explosion time, and $\mathbb P_x$ the law of $Y$ started at $Y(0)=x$. A density is a function $u\in L^1(0,\infty)$ with $u\ge0$ and $\|u\|_{L^1}=1$. The associated substochastic semigroup $\{P(t)\}_{t\ge0}$ on $L^1(0,\infty)$ is the strongly continuous semigroup such that, for each initial density $v$ with $\gamma v$ absolutely continuous, $(\gamma v)'\in L^1$, $\gamma(x)v(x)\to0$ as $x\to\infty$ and $\varphi v\in L^1$, $u(t)=P(t)v$ is a nonnegative solution of the equation above with $u(0)=v$ and

$$\int_B P(t)v(x)\,dx=\int_0^\infty\mathbb P_x\big(Y(t)\in B,\ t<t_\infty\big)\,v(x)\,dx$$

for every Borel set $B\subset(0,\infty)$. A density $v$ converges in $L^1$ to $u^*$ when $\|P(t)v-u^*\|_{L^1}\to0$ as $t\to\infty$.

Fix $\bar x>0$ and set $Q(x)=\int_x^{\bar x}\varphi(y)/\gamma(y)\,dy$ (another choice of $\bar x$ shifts $Q$ by a constant, which cancels in $u^*$). In the statement, $b>0$ is a constant and $c$ is the number defined there.

**Theorem.** If $h(x,y)=b^{-1}e^{-x/b}$, and if $c=\int_0^\infty\gamma(x)^{-1}e^{-x/b-Q(x)}dx<\infty$ and $\int_0^\infty e^{-x/b-Q(x)}dx<\infty$, every density converges in $L^1$ to

$$u^*(x)=\frac{1}{c\,\gamma(x)}\,e^{-x/b-Q(x)} .$$

## Expansion

In the exponential case the explicit fixed point recovers the gamma-like stationary density, now with a convergence guarantee.

## Sources

- M. C. Mackey, M. Tyran-Kamińska, R. Yvinec, *Dynamic behavior of stochastic gene expression models in the presence of bursting*, SIAM J. Appl. Math. 73 (2013); arXiv:1301.1797. <https://doi.org/10.48550/arXiv.1301.1797> — section *Continuous bursting model*, subsection *Exponentially distributed bursts*, first corollary.
