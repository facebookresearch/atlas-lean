# Stationary solutions and post-jump fixed points

This page concerns the piecewise deterministic Markov process (PDMP) for a gene product that decays deterministically and is produced in random bursts. It relates nonnegative solutions of the once-integrated stationary equation of the model to fixed points of the operator that moves the law of the amount just after one burst to the law just after the next.

**Model.** The amount $Y(t)>0$ of a gene product decays deterministically by $\dot y=-\gamma(y)$ and jumps up at random times $t_1<t_2<\dots$ with state-dependent intensity $\varphi(y)$; at a jump from $y$ a burst of size $e$ is added with density $h(\cdot,y)$, $\int_0^\infty h(x,y)\,dx=1$, where $h\ge0$ is measurable. Densities $u(t,x)$ evolve by

$$\partial_t u=\partial_x\big(\gamma(x)u\big)-\varphi(x)u+\int_0^x\varphi(y)\,u(t,y)\,h(x-y,y)\,dy .$$

Assume $\gamma$ is continuous and positive on $(0,\infty)$, $\varphi\ge0$ with $\varphi/\gamma$ locally integrable, and for some $\delta>0$

$$\int_0^\delta\frac{dx}{\gamma(x)}=\infty,\qquad \int_0^\delta\frac{\varphi(x)}{\gamma(x)}\,dx=\infty .$$

Fix $\bar x>0$ and set $Q(x)=\int_x^{\bar x}\varphi(y)/\gamma(y)\,dy$ (another choice of $\bar x$ shifts $Q$ by a constant, which cancels in $K$ and in $u^*$) and let $K$ be the transition operator on $L^1(0,\infty)$ of the post-jump chain $Y(t_k)$,

$$Kv(x)=\int_0^x h(x-z,z)\,\frac{\varphi(z)}{\gamma(z)}\,e^{-Q(z)}\int_z^\infty v(y)\,e^{Q(y)}\,dy\,dz .$$

**Theorem.** If $u^*\ge0$ with $\varphi u^*\in L^1$ solves $\gamma(x)u^*(x)=\int_0^x\overline H(x-y,y)\varphi(y)u^*(y)\,dy$, where $\overline H(x,y)=\int_x^\infty h(z,y)\,dz$, then $v^*(x)=\int_0^xh(x-y,y)\varphi(y)u^*(y)\,dy$ is a fixed point of $K$; conversely a nonnegative fixed point $v^*\in L^1$ of $K$ yields such a $u^*$ via the formula

$$u^*(x)=\frac{1}{\gamma(x)}\int_x^\infty e^{Q(y)-Q(x)}\,v^*(y)\,dy .$$

## Expansion

Fixed points of $K$ (the law right after a burst) and invariant densities of the semigroup are related by integrating the flow between jumps, which gives the formula for $u^*$.

## Sources

- M. C. Mackey, M. Tyran-Kamińska, R. Yvinec, *Dynamic behavior of stochastic gene expression models in the presence of bursting*, SIAM J. Appl. Math. 73 (2013); arXiv:1301.1797. <https://doi.org/10.48550/arXiv.1301.1797> — section *Continuous bursting model*, subsection *The general case*, first theorem (fixed points of $K$ and solutions of the stationary equation).
