# Super-exponential shocks and tail risks

Microeconomic shocks have *super-exponential tails* with shape parameter $\alpha \in (1, 2)$ if $\lim_{z\to\infty}z^{-\alpha}\log F(-z) = -k$ for some $k > 0$. Consider a sequence of economies, with Domar weights as in [aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md), sectoral dominance $\delta_n$ as in [sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md), and such shocks.

**Theorem.**

1. If $\liminf_n\delta_n < \infty$, the sequence exhibits no macroeconomic tail risks: $R_n(c\sqrt n)$ does not tend to $0$ for some $c > 0$.
2. If $\delta_n/n^{(\alpha-1)/\alpha} \to \infty$, the sequence exhibits macroeconomic tail risks.

## Depends on

- [Sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md)

## Proof depends on

- [Sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md)

## Proof sketch

A proof must adapt the two bounds of [sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md).

- *Part 2.* The dominant-sector lower bound now gives

    $$\log\Pr \gtrsim -k(c\sqrt n\,\|v\|/v_{\max})^{\alpha} = -k(cn/\delta_n)^{\alpha},$$

    which is $o(n)$ under the growth condition.

- *Part 1.* This needs an upper bound for weighted sums of i.i.d. Weibull-type variables with $\alpha < 2$, valid at deviations of order $\sqrt n$ standard deviations, along a subsequence with bounded $\delta_n$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section III.C, equation (6) and Proposition 6, with its proof in Appendix A, Section G. Pages 70 and 92–93.
