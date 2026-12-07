# Exponential bursts: fixed point of K

This page concerns the piecewise deterministic Markov process (PDMP) for a gene product that decays deterministically and is produced in random bursts, when burst sizes are exponential and independent of the current amount. It asks for an explicit fixed point of the operator of the chain of amounts just after each burst.

**Model.** The amount $Y(t)>0$ of a gene product decays deterministically by $\dot y=-\gamma(y)$ and jumps up at random times $t_1<t_2<\dots$ with state-dependent intensity $\varphi(y)$; at a jump from $y$ a burst of size $e$ is added with density $h(\cdot,y)$, $\int_0^\infty h(x,y)\,dx=1$, where $h\ge0$ is measurable. Densities $u(t,x)$ evolve by

$$\partial_t u=\partial_x\big(\gamma(x)u\big)-\varphi(x)u+\int_0^x\varphi(y)\,u(t,y)\,h(x-y,y)\,dy .$$

Assume $\gamma$ is continuous and positive on $(0,\infty)$, $\varphi\ge0$ with $\varphi/\gamma$ locally integrable, and for some $\delta>0$

$$\int_0^\delta\frac{dx}{\gamma(x)}=\infty,\qquad \int_0^\delta\frac{\varphi(x)}{\gamma(x)}\,dx=\infty .$$

Fix $\bar x>0$ and set $Q(x)=\int_x^{\bar x}\varphi(y)/\gamma(y)\,dy$ (another choice of $\bar x$ shifts $Q$ by a constant, which cancels in $K$) and let $K$ be the transition operator on $L^1(0,\infty)$ of the post-jump chain $Y(t_k)$,

$$Kv(x)=\int_0^x h(x-z,z)\,\frac{\varphi(z)}{\gamma(z)}\,e^{-Q(z)}\int_z^\infty v(y)\,e^{Q(y)}\,dy\,dz .$$

This formula also makes sense, with values in $[0,\infty]$, for every nonnegative measurable $v$ on $(0,\infty)$, and $v^*$ is a fixed point of $K$ when $Kv^*=v^*$. In the statement, $b>0$ is a constant.

**Lemma.** If $h(x,y)=b^{-1}e^{-x/b}$, then $v^*(x)=e^{-x/b-Q(x)}$ is a fixed point of $K$, that is $Kv^*=v^*$; when $\int_0^\infty e^{-x/b-Q(x)}dx<\infty$, $v^*$ is a fixed point of $K$ in $L^1(0,\infty)$.

## Sources

- M. C. Mackey, M. Tyran-Kamińska, R. Yvinec, *Dynamic behavior of stochastic gene expression models in the presence of bursting*, SIAM J. Appl. Math. 73 (2013); arXiv:1301.1797. <https://doi.org/10.48550/arXiv.1301.1797> — section *Continuous bursting model*, subsection *Exponentially distributed bursts*, the observation at its start that the integrable function $e^{-x/b-Q(x)}$ is a fixed point of $K$.
