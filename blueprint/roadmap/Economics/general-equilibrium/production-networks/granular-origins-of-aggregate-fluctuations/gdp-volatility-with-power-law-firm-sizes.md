# GDP volatility with power-law firm sizes

In the islands economy of [GDP volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md), let all firms have volatility $\sigma$. Let the sizes $S_1, S_2, \dots$ be i.i.d. with $\Pr(S > x) = ax^{-\zeta}$ for $x \ge a^{1/\zeta}$, where $a > 0$ and $\zeta \ge 1$. Let $h_N$ be the Herfindahl root of the first $N$ firms.

**Theorem.** There are nondegenerate random variables $v_\zeta$, not depending on $N$ or $\sigma$, such that, in distribution as $N \to \infty$:

- $(\ln N)\,h_N \to v_1$ when $\zeta = 1$;
- $N^{1-1/\zeta}\,h_N \to v_\zeta$ when $1 < \zeta < 2$.

When $\zeta > 2$, $\sqrt N\,h_N$ converges almost surely to the constant $E[S^2]^{1/2}/E[S]$. In each case $\sigma_{GDP} = \sigma h_N$.

## Depends on

- [GDP growth volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md)
- [Herfindahl root under i.i.d. firm sizes](herfindahl-root-under-i-i-d-firm-sizes.md)

## Proof depends on

- [GDP growth volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md)
- [Herfindahl root under i.i.d. firm sizes](herfindahl-root-under-i-i-d-firm-sizes.md)
- [Regularly varying tails lie in a stable domain of attraction](../../../../Probability/infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/in-domain-of-attraction-index-of-regularly-varying-tail.md)
- [Karamata's integral theorem](../../../../Probability/infinite-divisibility-regular-variation/regular-variation/karamata-integral.md)

## Proof sketch

A proof must:

- write $h_N = (\sum_iS_i^2)^{1/2}/\sum_iS_i$;
- show that $S^2$ has a regularly varying tail of index $\zeta/2 < 1$ with tail balance $1$, and apply [regularly varying tails lie in a stable domain of attraction](../../../../Probability/infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/in-domain-of-attraction-index-of-regularly-varying-tail.md) (the source's Theorem 5). The normalizers are $a_N \sim a^{2/\zeta}N^{2/\zeta}$;
- remove the centering. Since $S^2 \ge 0$ and its index is below $1$, the layer-cake formula and [Karamata's integral theorem](../../../../Probability/infinite-divisibility-regular-variation/regular-variation/karamata-integral.md) give

    $$b_N/a_N = N\,E[S^2\mathbf 1_{\{S^2 \le a_N\}}]/a_N \to \frac{\zeta/2}{1 - \zeta/2}.$$

    So $\sum_iS_i^2/a_N$ converges in distribution to the stable limit shifted by this constant, which is nonnegative since each $\sum_iS_i^2/a_N$ is, and nondegenerate;

- handle the denominator in two cases:
    - for $1 < \zeta < 2$, the mean is finite and $\frac1N\sum_iS_i \to E[S]$;
    - for $\zeta = 1$, the truncated mean grows like $a\ln N$, so $\sum_iS_i/(aN\ln N) \to 1$ in probability;
- combine the joint convergence of numerator and denominator by Slutsky's lemma;
- for $\zeta > 2$, apply part 2 of [GDP volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md).

The page assumes $\zeta > 2$ for the thin-tailed case; the source states equation (11), $\sigma_{GDP} \sim v_\zeta\,\sigma/N^{1/2}$, "for $\zeta \ge 2$".

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 2.3, equation (7); Section 2.4, Proposition 2 with equations (9)–(11); Appendix A, Theorem 5; proof in Appendix B. Locators are to NBER Working Paper 15286 (August 2009), with page numbers as printed. Pages 7–10 and 29–33.
