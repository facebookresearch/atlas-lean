# Sectoral dominance and exponential tails

For an economy with Domar weights $v_1, \dots, v_n$ as in [aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md), the *sectoral dominance* is

$$\delta = \frac{v_{\max}}{\|v\|/\sqrt n}, \qquad v_{\max} = \max_iv_i,\quad \|v\| = \Bigl(\sum_iv_i^2\Bigr)^{1/2}.$$

It equals $1$ for a simple economy. Microeconomic shocks have *exponential tails* if $\lim_{z\to\infty}\frac1z\log F(-z) = -\gamma$ for some $\gamma > 0$.

**Theorem.** Suppose the shocks have exponential tails, and consider a sequence of economies with sectoral dominance $\delta_n$.

1. The sequence exhibits macroeconomic tail risks if and only if $\delta_n \to \infty$.
2. If $\delta_n \to \infty$ and $\delta_n/\sqrt n \to 0$, the sequence exhibits macroeconomic tail risks even though $y_n/\sigma_n$ converges in distribution to a standard normal.

## Depends on

- [Macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md)
- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)

## Proof depends on

- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)

## Proof sketch

A proof must:

- for "if", bound $\Pr(y_n < -c\sqrt n\,\sigma_n)$ from below by the event that the dominant sector alone takes the deviation, as in [finite economies inherit microeconomic tail risks](finite-economies-inherit-microeconomic-tail-risks.md). This gives

    $$\log\Pr \gtrsim -\gamma c\sqrt n\,\|v\|/v_{\max} = -\gamma cn/\delta_n,$$

    which is $o(n)$;

- for "only if" along a subsequence with bounded $\delta_n$, bound the tail from above with an exponential Chernoff inequality, using the moment generating function of the shocks on the interval where it is finite, together with $\max_iv_i/\|v\| \le \delta_n/\sqrt n$;
- for part 2, check the Lindeberg condition, which holds since $\max_iv_i/\|v\| = \delta_n/\sqrt n \to 0$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section III.B, the measure of sectoral dominance and Proposition 5, with its proof in Appendix A, Section E. Pages 66–67 and 89–91.
