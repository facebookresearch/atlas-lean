# Invasion speed on the cancer stem cell slow manifold

Let $u(x,t)$ and $v(x,t)$ be the densities of cancer stem cells and non-stem tumour cells, $n=u+v$, and let $F:[0,\infty)\to[0,1]$ be a continuous [volume-limitation function](../part-02/volume-limitation.md) with $F(0)=1$ and $F(n)=0$ for $n\ge 1$, differentiable on $[0,1]$ with $F'(n)<0$ there (e.g. $F(n)=(1-n)^+$). With stem-cell self-renewal probability $p_s=\varepsilon$, slow motility $D=\varepsilon d$ and tumour-cell death rate $\alpha>0$,

$$u_t=\varepsilon du_{xx}+\varepsilon F(n)u,\qquad v_t=\varepsilon dv_{xx}+(1-\varepsilon)F(n)u+F(n)v-\alpha v .$$

**[Slow manifold](../part-02/slow-manifold.md).** As $\varepsilon\to 0$ the fast dynamics relaxes to

$$M=\{(u,v):\alpha v=F(u+v)(u+v)\},$$

which, over $0\le u\le 1$ is [the graph of a function $v_\alpha$](../part-02/mem-slow-manifold-iff.md), [apart from the trivial state $(0,0)$ when $\alpha<1$](../part-02/mem-slow-manifold-zero-iff.md), [with $v_\alpha(1)=0$](../part-02/slow-manifold-graph-endpoints.md), [differentiable on $[0,1]$ if $\alpha\ne 1$ and on $(0,1]$ if $\alpha=1$](../part-02/has-deriv-within-at-slow-manifold-graph.md). [If $\alpha<1$ it starts at $(0,v_\alpha^*)$ where $F(v^*_\alpha)=\alpha$; if $\alpha\ge 1$ it starts at $(0,0)$](../part-02/v-star-spec.md). Moreover [$\alpha_1>\alpha_2$ implies $v_{\alpha_1}(u)<v_{\alpha_2}(u)$ for $u\in(0,1)$](../part-02/slow-manifold-graph-lt-of-lt.md), and [the total density $n(u)=u+v_\alpha(u)$ is strictly increasing along $M$](../part-02/total-density-strict-mono-on.md). On the slow time scale $\tau=\varepsilon t$ the stem cells obey the [Fisher–KPP-type equation](../part-02/reaction-fisher-kpp.md)

$$u_\tau=du_{xx}+F\bigl(u+v_\alpha(u)\bigr)u .$$

**[Theorem (invasion paradox)](../part-02/invasion-converges-to-minimal-front.md).** For a [solution of the reduced equation](../part-02/is-reduced-solution.md) with [invasion initial data](../part-02/is-invasion-data.md) (monotonically decreasing, tending to $1$ at $-\infty$ and vanishing beyond some $x^*$), $u$ converges to [a travelling wave](../part-02/is-travelling-front.md) with [minimal speed](../part-02/invasion-speed.md)

$$\sigma^*=\begin{cases}2\sqrt{d\alpha},&0<\alpha<1,\\ 2\sqrt d,&\alpha\ge 1.\end{cases}$$

So [the invasion speed increases with the death rate of non-stem cells up to $\alpha=1$, and the two branches join continuously](../part-02/invasion-speed-paradox.md).

## Sources

- A. Shyntar, A. Patel, M. Rhodes, H. Enderling, T. Hillen, "The tumor invasion paradox in cancer stem cell-driven solid tumors", Bulletin of Mathematical Biology 84(12) (2022) 139, <https://doi.org/10.1007/s11538-022-01086-4>, PMCID PMC9613767. Eqs. (4)–(11), Lemmas 1–4 and Theorem 1.
