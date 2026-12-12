# Tail ratios of simple economies

Consider a sequence of simple economies, $\mu = 0$ and $\beta_i = 1/n$, so that $y_n = \frac1n\sum_{i=1}^n\epsilon_i$ with i.i.d. shocks as in [macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md). Let $\tau_n > 0$ with $\tau_n \to \infty$. A shock distribution is *light-tailed* if $E[e^{b\epsilon_1}] < \infty$ for some $b > 0$.

**Theorem.**

1. If $\tau_n/\sqrt n \to 0$, then $R_n(\tau_n) \to 1$ for every light-tailed shock distribution.
2. If $\tau_n/\sqrt n \to \infty$, then there are light-tailed shock distributions with $R_n(\tau_n) \to 0$.

This motivates the scaling $\tau_n = c\sqrt n$ in the definition of macroeconomic tail risks for sequences.

## Depends on

- [Macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md)

## Proof depends on

- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)

## Proof sketch

A proof must:

- for part 1, apply a moderate-deviations theorem for sums of i.i.d. light-tailed variables: $\log\Pr(\sum_i\epsilon_i < -\tau_n\sqrt n) \sim -\tau_n^2/2$ when $\tau_n \to \infty$ and $\tau_n = o(\sqrt n)$. Together with $\log\Phi(-\tau) \sim -\tau^2/2$ this gives the claim. The light-tail condition must be checked against the hypotheses of the cited moderate-deviations result (the source uses a Cramér-type condition);
- for part 2, exhibit a distribution, for instance a symmetric exponential, and use the large-deviations lower bound obtained from one shock taking the whole deviation. This gives $\log\Pr(y_n < -\tau_n\sigma_n) \ge -C\tau_n\sqrt n$, which is $o(\tau_n^2)$ when $\tau_n/\sqrt n \to \infty$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section II.B, Proposition 3, with its proof in Appendix A, Section C. Pages 64–65 and 87–89.
