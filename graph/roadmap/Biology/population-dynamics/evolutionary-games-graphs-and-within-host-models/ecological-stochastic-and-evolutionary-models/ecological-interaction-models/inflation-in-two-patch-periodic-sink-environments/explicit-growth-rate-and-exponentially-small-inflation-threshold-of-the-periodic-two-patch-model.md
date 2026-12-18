# Explicit growth rate and exponentially small inflation threshold of the periodic two-patch model

**Model (periodic $(1)$-model).** Fix $0<\varepsilon<1$, a half-period $T>0$ and a dispersal rate $m$. Let $u$ be the [switching signal](../../switching-signal.md) of period $2T$, equal to $+1$ on $[0,T)$ and $-1$ on $[T,2T)$. Densities $x_1,x_2$ in two patches obey

$$\dot x_1=(u(t)-\varepsilon)x_1+m(x_2-x_1),\qquad \dot x_2=(-u(t)-\varepsilon)x_2+m(x_1-x_2);$$

a [solution](../../is-two-patch-solution.md) is continuous for $t\ge0$ and satisfies the system with right derivatives at every $t\ge0$. Each patch alternates between growth rate $1-\varepsilon>0$ and $-(1+\varepsilon)<0$, out of phase with the other, so each patch alone is a sink (mean rate $-\varepsilon$). With $b=e^{T\sqrt{1+m^2}}$ and $C=m^2b^4+2m^2b^2+4b^2+m^2$, let

$$\Delta(\varepsilon,m,T)=\frac{1}{2T}\ln\frac{m^2b^4+2b^2+m^2+m(b^2-1)\sqrt C}{2(1+m^2)b^2}-(m+\varepsilon)$$

be the [explicit growth rate](../../growth-rate.md); *inflation* means $\Delta>0$.

**Statements.**

1. *(Growth rate.)* For $m\ge0$ and $T>0$, every initial value in $\mathbb R^2$ starts a solution, and every solution with $x_1(0)>0$ and $x_2(0)>0$ has $\frac1t\ln x_i(t)\to\Delta(\varepsilon,m,T)$ as $t\to\infty$, for $i=1,2$. Moreover $\Delta(\varepsilon,0,T)=-\varepsilon$.
2. *(Limits.)* $\lim_{T\to\infty}\Delta=\sqrt{1+m^2}-(m+\varepsilon)$ for $m>0$, and $\lim_{T\to0^+}\Delta=-\varepsilon$ for $m\ge0$; for fixed $T>0$, $\Delta\to-\varepsilon$ as $m\to0^+$ and as $m\to\infty$, so there are $m_1>0$ and $m_2$ with $\Delta<0$ for $0<m<m_1$ and for $m>m_2$: inflation can only occur at intermediate dispersal.
3. *(Threshold in the period.)* There is $T_0>0$ with $\Delta(\varepsilon,m,T)<0$ for all $m>0$ and $0<T<T_0$: very fast switching never produces inflation. For $0<m<\frac{1-\varepsilon^2}{2\varepsilon}$ there is $T^*\ge T_0$ with $\Delta<0$ for $0<T<T^*$ and $\Delta>0$ for $T>T^*$.
4. *(Exponentially small dispersal threshold.)* The [dispersal threshold](../../dispersal-inflation-threshold.md) $m^*(\varepsilon,T)$, the infimum of the $m>0$ with $\Delta(\varepsilon,m,T)>0$, satisfies $m^*(\varepsilon,T)\sim e^{-(1-\varepsilon)T}$ as $T\to\infty$.

## Related topics

- [Rate functional of the two-patch model with random switching times](../../random-switching-rate.md): the growth rate $\Delta(\varepsilon, m, \mu)$ of the model whose half-periods are replaced by i.i.d. durations of law $\mu$, as an ergodic average over the stationary law of the log-ratio process.
- [Almost sure growth rate of the two-patch model with random switching times](../../tendsto-log-div-random-switching-rate.md): for i.i.d. durations with finite mean and no atom at $0$, the stationary log-ratio law is unique and every positive solution grows almost surely at that rate.
- [Slow random switching recovers the frozen growth rate of the two-patch model](../../tendsto-random-switching-rate-at-top.md): that rate tends to $\sqrt{1+m^2} - m - \varepsilon$ as the mean switching time tends to infinity, and is positive for all large mean switching times when $m < \frac{1-\varepsilon^2}{2\varepsilon}$.

## Sources

- Michel Benaïm, Claude Lobry, Tewfik Sari and Edouard Strickler, "Untangling the role of temporal and spatial variations in persistence of populations", Theoretical Population Biology 154 (2023), 1–26, <https://doi.org/10.1016/j.tpb.2023.07.003>; numbering as in arXiv:2111.12633: Section 2 (periodic $(1)$-model, Propositions 2.4-2.8 on $\Delta(\varepsilon,m,T)$, Propositions 2.10-2.14 on random switching and random choice), with the general dispersal-induced growth criterion recalled as Theorem 2.2 from Katriel (2022). Statements 1 to 4 are its Propositions 2.4, 2.6, 2.7, 2.8, 2.9 and 2.10, with Appendices D–G; the source defines $\Delta(\varepsilon,m,T)$ as a time average along the periodic solution of its equation (17), shows that it is the limit of $\frac{1}{2t}\ln(x_1(t)x_2(t))$ (Proposition 2.4), and proves the closed form as Proposition 2.7.
