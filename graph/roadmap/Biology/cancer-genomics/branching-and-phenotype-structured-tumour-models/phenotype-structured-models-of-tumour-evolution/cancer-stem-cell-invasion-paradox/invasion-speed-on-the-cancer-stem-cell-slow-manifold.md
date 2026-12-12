# Invasion speed on the cancer stem cell slow manifold

Let $u(x,t)$ and $v(x,t)$ be the densities of cancer stem cells and non-stem tumour cells, $n=u+v$, and let $F:[0,\infty)\to[0,1]$ be a continuous [volume-limitation function](../part-02/volume-limitation.md) with $F(0)=1$ and $F(n)=0$ for $n\ge 1$, differentiable on $[0,1]$ with $F'(n)<0$ there (e.g. $F(n)=(1-n)^+$). With stem-cell self-renewal probability $p_s=\varepsilon$, slow motility $D=\varepsilon d$ and tumour-cell death rate $\alpha>0$, Shyntar et al. show that

$$u_t=\varepsilon du_{xx}+\varepsilon F(n)u,\qquad v_t=\varepsilon dv_{xx}+(1-\varepsilon)F(n)u+F(n)v-\alpha v .$$

**[Slow manifold](../part-02/slow-manifold.md).** As $\varepsilon\to 0$ the fast dynamics relaxes to

$$M=\{(u,v):\alpha v=F(u+v)(u+v)\},$$

which, over $0\le u\le 1$ is [the graph of a function $v_\alpha$](../part-02/mem-slow-manifold-iff.md), [apart from the trivial state $(0,0)$ when $\alpha<1$](../part-02/mem-slow-manifold-zero-iff.md), [with $v_\alpha(1)=0$](../part-02/slow-manifold-graph-endpoints.md), [differentiable on $[0,1]$ if $\alpha\ne 1$ and on $(0,1]$ if $\alpha=1$](../part-02/has-deriv-within-at-slow-manifold-graph.md). [If $\alpha<1$ it starts at $(0,v_\alpha^*)$ where $F(v^*_\alpha)=\alpha$; if $\alpha\ge 1$ it starts at $(0,0)$](../part-02/v-star-spec.md). Moreover [$\alpha_1>\alpha_2$ implies $v_{\alpha_1}(u)<v_{\alpha_2}(u)$ for $u\in(0,1)$](../part-02/slow-manifold-graph-lt-of-lt.md), and [the total density $n(u)=u+v_\alpha(u)$ is strictly increasing along $M$](../part-02/total-density-strict-mono-on.md). Shyntar et al. derive that on the slow time scale $\tau=\varepsilon t$ the stem cells obey the [Fisher–KPP-type equation](../part-02/reaction-fisher-kpp.md)

$$u_\tau=du_{xx}+F\bigl(u+v_\alpha(u)\bigr)u ;$$

the reduction $\varepsilon\to 0$ itself is their derivation (Eqs. (4)-(8) and (11)) and is not stated as a Lean declaration.

**Travelling fronts.** Assume in addition that $F$ is continuously differentiable on $[0,1]$ and $d>0$. A [travelling front](../part-02/is-travelling-front.md) of speed $\sigma$ — a twice continuously differentiable profile $\varphi$ with $0<\varphi<1$, $\varphi(z)\to 1$ as $z\to-\infty$, $\varphi(z)\to 0$ as $z\to\infty$ and $d\varphi''+\sigma\varphi'+F(\varphi+v_\alpha(\varphi))\varphi=0$ — [exists if and only if $\sigma\ge\sigma^*$](../part-02/invasion-converges-to-minimal-front.md), where

$$\sigma^*=\begin{cases}2\sqrt{d\alpha},&0<\alpha<1,\\ 2\sqrt d,&\alpha\ge 1,\end{cases}$$

([the minimal speed](../part-02/invasion-speed.md)); [no front of speed below $\sigma^*$ exists](../part-02/not-is-travelling-front-of-sq-lt.md) even without this extra regularity on $F$. **[Convergence to the minimal front](../part-02/invasion-converges-to-minimal-front.md).** Every [solution of the reduced equation](../part-02/is-reduced-solution.md) with values in $[0,1]$ whose initial data are [invasion data](../part-02/is-invasion-data.md) — continuous, nonincreasing, taking values in $[0,1]$, tending to $1$ as $x\to-\infty$ and vanishing beyond some $x^*$ — converges in shape to a front $\varphi$ of speed $\sigma^*$: there is a position $m(\tau)$ with $m(\tau)/\tau\to\sigma^*$ such that $u(x+m(\tau),\tau)\to\varphi(x)$ uniformly in $x\in\mathbb R$ as $\tau\to\infty$.

So [the invasion speed increases with the death rate of non-stem cells up to $\alpha=1$, and the two branches join continuously](../part-02/invasion-speed-paradox.md).

## Remarks

**The source's claims beyond the statement above.**

> ... the nontrivial steady states define the slow manifold $M := \{(u, v) : \alpha v = F(u + v)(u + v)\}$.

— Eq. (6).

> **Lemma 1** Assume $\alpha > 0$. The slow manifold $M$ from (6) has the following properties
>
> 1. The slow manifold can be written as a graph $v_\alpha(u)$ for $0 \le u \le 1$.
> 2. The graph $v_\alpha(u)$ is differentiable and has the derivative $v_\alpha'(u) = \dfrac{F'(n(u))\,n(u)+F(n(u))}{\alpha-F'(n(u))\,n(u)-F(n(u))}$, (9) where $n(u) = u + v_\alpha(u)$ denotes the total cell density on $M$.

— Lemma 1, items 1–2. As a formula, $M$ also contains the trivial state $(0,0)$ when $\alpha<1$, so item 1 holds as stated only once $(0,0)$ is removed ([`mem-slow-manifold-zero-iff.md`](../part-02/mem-slow-manifold-zero-iff.md) states the corrected fact); and $v_\alpha$ is not differentiable at $u=0$ when $\alpha=1$, where the source's own proof of its Lemma 3 finds $\lim_{u\to 0}v_1'(u)=+\infty$ and calls $\alpha=1$ "a limiting case" ([`slow-manifold-graph-slope-zero.md`](../part-02/slow-manifold-graph-slope-zero.md) states the corrected fact).

> **Theorem 1** Assume that $\alpha > 0$ and that the assumptions A1–A3 hold. Let $v_\alpha(u)$ denote the parameterization of $v$ on the slow manifold $M$ given implicitly by (6). Let $u(x, \tau)$ be a solution of (11) with invasion initial conditions. (i) If $a$ [sic, $\alpha$] $\ge 1$, then $u(x, \tau)$ converges to a travelling wave with a minimum wave speed $\sigma^* = 2\sqrt d$. (ii) If $\alpha < 1$, then $u(x, \tau)$ converges to a travelling wave with a minimum wave speed $\sigma^* = 2\sqrt{d\alpha}$. These cases connect continuously for $\alpha \to 1$.

— Theorem 1. The linked statement adds hypotheses the source leaves to its modelling assumptions A1–A3: $F$ continuously differentiable on $[0,1]$ (not just differentiable) and $d>0$, and invasion data that are continuous and take values in $[0,1]$ (the source's Definition 2 states only monotonicity and the two limits). It also states, as one "if and only if", both that fronts exist for every $\sigma\ge\sigma^*$ and that none exists below it; the second half is proved on its own page regardless of the extra regularity, [`not-is-travelling-front-of-sq-lt.md`](../part-02/not-is-travelling-front-of-sq-lt.md).

## Sources

- A. Shyntar, A. Patel, M. Rhodes, H. Enderling, T. Hillen, "The tumor invasion paradox in cancer stem cell-driven solid tumors", Bulletin of Mathematical Biology 84(12) (2022) 139, <https://doi.org/10.1007/s11538-022-01086-4>, PMCID PMC9613767. Eqs. (4)–(11), Lemmas 1–4 and Theorem 1.
