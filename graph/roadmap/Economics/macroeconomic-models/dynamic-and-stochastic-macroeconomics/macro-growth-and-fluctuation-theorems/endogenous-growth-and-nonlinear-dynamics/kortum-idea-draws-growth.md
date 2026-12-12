# Kortum growth from extreme-value idea draws

If research generates ideas whose productivities are independent draws from a Pareto-tailed distribution and only the best idea is used, the productivity frontier is asymptotically Frechet, and steady-state productivity growth equals research-labor growth divided by the tail index.

**Setting.** Ideas arrive as a Poisson process with cumulative intensity $K_t=\int_0^t\alpha R_s\,ds$, where $R_s>0$ is research labor and $\alpha>0$. Each idea has a productivity drawn independently from a distribution $F$ on $(0,\infty)$ with Pareto tail: there are $\theta>0$ and $c>0$ with

$$
\lim_{q\to\infty}q^{\theta}\big(1-F(q)\big)=c.
$$

The frontier $Q_t$ is the largest productivity among ideas arrived by $t$, with $Q_t=0$ if none has arrived. Use $\log 0=-\infty$ in the growth-rate limit, or condition the finite-date log on the nonempty sample; the empty-sample probability tends to zero. Research labor grows at rate $n>0$: $R_t=R_0e^{nt}$.

**Theorem (Kortum 1997).** For each $t$ and $q\ge0$, $\Pr(Q_t\le q)=\exp\big(-K_t(1-F(q))\big)$, and as $t\to\infty$

$$
\Pr\Big(Q_t\le (cK_t)^{1/\theta}x\Big)\to\exp\big(-x^{-\theta}\big),\qquad x>0,
$$

so the frontier is asymptotically Frechet with scale $(cK_t)^{1/\theta}$. Consequently $\frac{1}{t}\log Q_t\to n/\theta$ in probability, and steady-state productivity growth is $g=n/\theta$, proportional to the growth rate of research labor.

## Depends on

None.

## Proof depends on

None.

## Expansion

- The number of ideas with productivity above $q$ is Poisson with mean $K_t(1-F(q))$, which gives the exact frontier distribution.
- Substitute $q=(cK_t)^{1/\theta}x$ and use the tail limit to get $K_t(1-F(q))\to x^{-\theta}$.
- Since $K_t$ grows asymptotically at rate $n$, the Frechet scale grows at rate $n/\theta$ and the normalized frontier is tight, giving the growth rate.

## Sources

- [Kortum, Research, patenting, and technological change, Econometrica 65 (1997)](https://doi.org/10.2307/2171741)
