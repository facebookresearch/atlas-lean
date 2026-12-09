# Pareto Domar weights and tail risks

An economy has *Pareto Domar weights* with exponent $\eta > 0$ if $v_i = c\,i^{-1/\eta}$ for $i = 1, \dots, n$ and some $c > 0$. Consider a sequence of such economies with a common exponent $\eta$, with Domar weights as in [aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md) and microeconomic shocks with exponential tails, as in [sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md).

**Theorem.**

1. The sectoral dominance $\delta_n$ tends to infinity for every $\eta > 0$: it grows like $\sqrt n$ for $\eta < 2$, like $\sqrt{n/\log n}$ for $\eta = 2$, and like $n^{1/\eta}$ for $\eta > 2$. Hence the sequence exhibits macroeconomic tail risks for all $\eta > 0$.
2. If $\eta \ge 2$, then $y_n/\sigma_n$ converges in distribution to a standard normal.
3. If $\eta > 2$, then $\limsup_n\|v\|\sqrt n/(\sum_iv_i) < \infty$. That is, with the Domar weights normalized to a fixed total, aggregate volatility decays at rate $1/\sqrt n$.

## Depends on

- [Sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md)

## Proof depends on

- [Sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md)

## Proof sketch

A proof must:

- compute $\|v\|^2 = c^2\sum_{i\le n}i^{-2/\eta}$ by comparison with integrals: it is bounded for $\eta < 2$, of order $\log n$ for $\eta = 2$, and of order $n^{1-2/\eta}$ for $\eta > 2$. With $v_{\max} = c$, this gives the three growth rates of $\delta_n$; part 1 then follows from part 1 of [sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md);
- for part 2, check that $\delta_n/\sqrt n \to 0$ exactly when $\eta \ge 2$, and apply part 2 of that page;
- for part 3, use the normalization by $\sum_iv_i$ in the statement, which grows like $n^{1-1/\eta}$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section III.B, Definition 4, Corollary 1 and footnote 17; Section III.D, Example 4; proof of Corollary 1 in Appendix A, Section F. Pages 69–71 and 91–92.
