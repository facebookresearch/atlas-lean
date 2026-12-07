# Asymptotic stability of the bursting PDMP

This page concerns the piecewise deterministic Markov process (PDMP) for a gene product that decays deterministically and is produced in random bursts. It asks under which condition, given in terms of a positive fixed point of the post-jump operator, the law of the amount converges to a stationary density from every initial density.

**Model.** The amount $Y(t)>0$ of a gene product decays deterministically by $\dot y=-\gamma(y)$ and jumps up at random times with state-dependent intensity $\varphi(y)$; at a jump from $y$ a burst of size $e$ is added with density $h(\cdot,y)$, $\int_0^\infty h(x,y)\,dx=1$, where $h\ge0$ is measurable. Densities $u(t,x)$ evolve by

$$\partial_t u=\partial_x\big(\gamma(x)u\big)-\varphi(x)u+\int_0^x\varphi(y)\,u(t,y)\,h(x-y,y)\,dy .$$

Assume $\gamma$ is continuous and positive on $(0,\infty)$, $\varphi\ge0$ with $\varphi/\gamma$ locally integrable, and for some $\delta>0$

$$\int_0^\delta\frac{dx}{\gamma(x)}=\infty,\qquad \int_0^\delta\frac{\varphi(x)}{\gamma(x)}\,dx=\infty .$$

**Semigroup.** Let $t_1<t_2<\dots$ be the jump times of the minimal process $Y$, $t_\infty=\lim_{k\to\infty}t_k$ its explosion time, and $\mathbb P_x$ the law of $Y$ started at $Y(0)=x$. A density is a function $u\in L^1(0,\infty)$ with $u\ge0$ and $\|u\|_{L^1}=1$. The associated substochastic semigroup $\{P(t)\}_{t\ge0}$ on $L^1(0,\infty)$ is the strongly continuous semigroup such that, for each initial density $v$ with $\gamma v$ absolutely continuous, $(\gamma v)'\in L^1$, $\gamma(x)v(x)\to0$ as $x\to\infty$ and $\varphi v\in L^1$, $u(t)=P(t)v$ is a nonnegative solution of the equation above with $u(0)=v$ and

$$\int_B P(t)v(x)\,dx=\int_0^\infty\mathbb P_x\big(Y(t)\in B,\ t<t_\infty\big)\,v(x)\,dx$$

for every Borel set $B\subset(0,\infty)$. It is substochastic (stochastic) when each $P(t)$ maps every nonnegative $u\in L^1$ to a nonnegative function with $\|P(t)u\|_{L^1}\le\|u\|_{L^1}$ (with equality). A density $u^*$ is stationary, or invariant, when $P(t)u^*=u^*$ for all $t\ge0$. The limit $\|P(t)v-u^*\|_{L^1}\to0$ is taken as $t\to\infty$.

Fix $\bar x>0$ and set $Q(x)=\int_x^{\bar x}\varphi(y)/\gamma(y)\,dy$ (another choice of $\bar x$ shifts $Q$ by a constant, which cancels in $K$ and in $u^*$) and let $K$ be the transition operator of the post-jump chain $Y(t_k)$,

$$Kv(x)=\int_0^x h(x-z,z)\,\frac{\varphi(z)}{\gamma(z)}\,e^{-Q(z)}\int_z^\infty v(y)\,e^{Q(y)}\,dy\,dz .$$

An invariant density of $K$ is a density $v^*$ with $Kv^*=v^*$, and $v^*>0$ a.e. means $v^*(x)>0$ for almost every $x>0$.

**Theorem.** If $K$ has an invariant density $v^*>0$ a.e. and

$$c:=\int_0^\infty\frac{1}{\gamma(x)}\int_x^\infty e^{Q(y)-Q(x)}v^*(y)\,dy\,dx<\infty,$$

then $P(t)$ is stochastic and $\|P(t)v-u^*\|_{L^1}\to0$ for every initial density $v$, where

$$u^*(x)=\frac{1}{c\,\gamma(x)}\int_x^\infty e^{Q(y)-Q(x)}\,v^*(y)\,dy$$

is the unique stationary density.

## Expansion

Uniqueness of the invariant density comes from strict positivity of the resolvent near $0$: for two distinct densities the $L^1$ contraction is strict. Mean ergodicity of $K$ implies the semigroup is stochastic (non-explosive), by the Tyran-Kamińska theory of substochastic semigroups attached to jump processes. Fixed points of $K$ (the law right after a burst) and invariant densities of the semigroup are related by integrating the flow between jumps, which gives the formula for $u^*$. Finally $P(t)$ is partially integral and has a unique positive invariant density, so the Pichór–Rudnicki theorem gives asymptotic stability.

## Sources

- M. C. Mackey, M. Tyran-Kamińska, R. Yvinec, *Dynamic behavior of stochastic gene expression models in the presence of bursting*, SIAM J. Appl. Math. 73 (2013); arXiv:1301.1797. <https://doi.org/10.48550/arXiv.1301.1797> — section *Continuous bursting model*, subsection *The general case*, second theorem (stochasticity and convergence to the unique stationary density).
