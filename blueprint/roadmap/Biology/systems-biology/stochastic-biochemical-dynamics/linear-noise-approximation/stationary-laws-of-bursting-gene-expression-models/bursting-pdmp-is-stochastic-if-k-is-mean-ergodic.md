# Bursting PDMP is stochastic if K is mean ergodic

This page concerns the piecewise deterministic Markov process (PDMP) for the amount of a gene product that decays deterministically and is produced in random bursts. It asks when the semigroup of this process on $L^1(0,\infty)$ conserves mass, in terms of the operator of the chain of amounts just after each burst.

**Model.** The amount $Y(t)>0$ of a gene product decays deterministically by $\dot y=-\gamma(y)$ and jumps up at random times with state-dependent intensity $\varphi(y)$; at a jump from $y$ a burst of size $e$ is added with density $h(\cdot,y)$, $\int_0^\infty h(x,y)\,dx=1$, where $h\ge0$ is measurable. Densities $u(t,x)$ evolve by

$$\partial_t u=\partial_x\big(\gamma(x)u\big)-\varphi(x)u+\int_0^x\varphi(y)\,u(t,y)\,h(x-y,y)\,dy .$$

Assume $\gamma$ is continuous and positive on $(0,\infty)$, $\varphi\ge0$ with $\varphi/\gamma$ locally integrable, and for some $\delta>0$

$$\int_0^\delta\frac{dx}{\gamma(x)}=\infty,\qquad \int_0^\delta\frac{\varphi(x)}{\gamma(x)}\,dx=\infty .$$

**Semigroup.** Let $t_1<t_2<\dots$ be the jump times of the minimal process $Y$, $e_k$ the burst size added at $t_k$, $t_\infty=\lim_{k\to\infty}t_k$ the explosion time, and $\mathbb P_x$ the law of $Y$ started at $Y(0)=x$. A density is a function $u\in L^1(0,\infty)$ with $u\ge0$ and $\|u\|_{L^1}=1$. The associated substochastic semigroup $\{P(t)\}_{t\ge0}$ on $L^1(0,\infty)$ is the strongly continuous semigroup such that, for each initial density $v$ with $\gamma v$ absolutely continuous, $(\gamma v)'\in L^1$, $\gamma(x)v(x)\to0$ as $x\to\infty$ and $\varphi v\in L^1$, $u(t)=P(t)v$ is a nonnegative solution of the equation above with $u(0)=v$ and

$$\int_B P(t)v(x)\,dx=\int_0^\infty\mathbb P_x\big(Y(t)\in B,\ t<t_\infty\big)\,v(x)\,dx$$

for every Borel set $B\subset(0,\infty)$. It is substochastic (stochastic) when each $P(t)$ maps every nonnegative $u\in L^1$ to a nonnegative function with $\|P(t)u\|_{L^1}\le\|u\|_{L^1}$ (with equality).

Fix $\bar x>0$ and set $Q(x)=\int_x^{\bar x}\varphi(y)/\gamma(y)\,dy$ (another choice of $\bar x$ shifts $Q$ by a constant, which cancels in $K$) and let $K$ be the transition operator of the post-jump chain $Y(t_k)$,

$$Kv(x)=\int_0^x h(x-z,z)\,\frac{\varphi(z)}{\gamma(z)}\,e^{-Q(z)}\int_z^\infty v(y)\,e^{Q(y)}\,dy\,dz .$$

The operator $K$ is mean ergodic if for every nonnegative $v\in L^1(0,\infty)$ the averages $\frac1n\sum_{j=0}^{n-1}K^jv$ converge in $L^1$ as $n\to\infty$.

**Proposition.** Let $\{P(t)\}$ be the associated substochastic semigroup on $L^1(0,\infty)$; it is stochastic whenever $K$ is mean ergodic.

## Expansion

The divergence of $\int_0\varphi/\gamma$ ensures that from every state a jump occurs in finite time, so the post-jump chain is well defined and solves the stochastic recurrence $Y(t_k)=Q^{-1}(Q(Y(t_{k-1}))+\varepsilon_k)+e_k$ with $\varepsilon_k$ standard exponential. Mean ergodicity of $K$ implies the semigroup is stochastic (non-explosive), by the Tyran-Kamińska theory of substochastic semigroups attached to jump processes.

## Sources

- M. C. Mackey, M. Tyran-Kamińska, R. Yvinec, *Dynamic behavior of stochastic gene expression models in the presence of bursting*, SIAM J. Appl. Math. 73 (2013); arXiv:1301.1797. <https://doi.org/10.48550/arXiv.1301.1797> — section *Continuous bursting model*, subsection *The general case*, second proposition (mean ergodicity of $K$ implies that the semigroup is stochastic).
