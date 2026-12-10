# Size-dependent firm volatility

In the islands economy of [GDP volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md), let the sizes be i.i.d. with $\Pr(S > x) = x^{-\zeta}$ for $x \ge 1$, with $\zeta \ge 1$. Let a firm of size $S$ have volatility $\sigma_{\mathrm{Firm}}(S) = kS^{-\alpha}$, with $k > 0$ and $0 < \alpha < 1$. Let the shocks $\varepsilon_i$ be i.i.d., independent of the sizes, symmetric, with variance $1$ and $E|\varepsilon_1|^p < \infty$ for some $p > \max\{2, \zeta/(1-\alpha)\}$, and assume $\zeta \ne 2(1-\alpha)$. Set

$$\alpha' = \min\Bigl(\frac12,\ 1 - \frac{1-\alpha}{\zeta}\Bigr).$$

**Theorem.** GDP growth can be written as

$$\frac{\Delta Y_t}{Y_t} = kN^{-\alpha'}g_t \ \text{ if } \zeta > 1, \qquad \frac{\Delta Y_t}{Y_t} = k\,\frac{N^{-\alpha'}}{\ln N}\,g_t \ \text{ if } \zeta = 1,$$

where $g_t$ converges in distribution, as $N \to \infty$, to a nondegenerate law. When $\zeta > 1$ the limit is a Lévy stable law with exponent $\min\{\zeta/(1-\alpha), 2\}$. The page assumes the hypotheses on the shocks, $\alpha < 1$ and $\zeta \ne 2(1-\alpha)$; the source's Proposition 3 assumes an islands economy with $P(S > x) = x^{-\zeta}$, $\zeta \in [1, \infty)$, and $\sigma_{\mathrm{Firm}}(S) = kS^{-\alpha}$ "for some $\alpha > 0$". Consequently, under Zipf's law ($\zeta = 1$) with $\alpha \le 1/2$, $\alpha' = \alpha$: firm and GDP volatilities scale with the same exponent in size.

## Remarks

The source prints equation (13) as $\alpha' = \min\bigl(\frac12,\ 1 + \alpha - \frac1\zeta\bigr)$; its proof of Proposition 3 concludes $\alpha' = 1 - \max\bigl(\frac12, \frac{1-\alpha}{\zeta}\bigr) = \min\bigl(\frac12,\ 1 - \frac{1-\alpha}{\zeta}\bigr)$, the form above. The two agree when $\zeta = 1$.

## Depends on

- [GDP growth volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md)
- [Herfindahl root under i.i.d. firm sizes](herfindahl-root-under-i-i-d-firm-sizes.md)

## Proof depends on

- [GDP volatility with power-law firm sizes](gdp-volatility-with-power-law-firm-sizes.md)

## Proof sketch

A proof must:

- write $\Delta Y_t/Y_t = k\sum_iS_i^{1-\alpha}\varepsilon_i/\sum_iS_i$;
- show by Breiman's lemma, using the moment bound on $\varepsilon$, that $S^{1-\alpha}\varepsilon$ has a symmetric regularly varying tail of index $\zeta/(1-\alpha)$;
- apply the stable limit theorem when this index is below $2$, and the central limit theorem otherwise;
- normalize by the denominator as in [GDP volatility with power-law firm sizes](gdp-volatility-with-power-law-firm-sizes.md), with Slutsky's lemma.

The exponent $\alpha'$ comes from comparing $N^{(1-\alpha)/\zeta}$ (or $N^{1/2}$) with the order $N$ (or $N\ln N$) of the denominator.

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 2.5, equation (12), Proposition 3 with equations (13)–(16), and Corollary 1. Locators are to NBER Working Paper 15286 (August 2009), with page numbers as printed. Pages 10–12.
