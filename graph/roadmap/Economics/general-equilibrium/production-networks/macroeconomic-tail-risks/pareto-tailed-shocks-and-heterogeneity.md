# Pareto-tailed shocks and heterogeneity

Microeconomic shocks have *Pareto tails* with index $\lambda > 2$ if $\lim_{z\to\infty}\frac{\log F(-z)}{\log z} = -\lambda$. Consider sequences of economies as in [macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md), compared as in [tail risks along general deviation sequences](tail-risks-along-general-deviation-sequences.md).

**Theorem.**

1. If the shocks are Pareto-tailed, every sequence of economies exhibits macroeconomic tail risks.
2. For a sequence of simple economies with Pareto-tailed shocks, there is a sequence of economies with exponential-tailed shocks that exhibits strictly more macroeconomic tail risks.
3. For a sequence of simple economies with Pareto-tailed shocks, there is a sequence of economies with Pareto Domar weights and exponential-tailed shocks that exhibits the same macroeconomic tail risks, in the sense that each exhibits weakly more than the other.

## Depends on

- [Macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md)
- [Tail risks along general deviation sequences](tail-risks-along-general-deviation-sequences.md)

## Proof depends on

- [Tail risks along general deviation sequences](tail-risks-along-general-deviation-sequences.md)
- [Pareto Domar weights and tail risks](pareto-domar-weights-and-tail-risks.md)

## Proof sketch

A proof must:

- for part 1, use the one-big-shock lower bound:

    $$\log\Pr(y_n < -c\sqrt n\,\sigma_n) \ge \log\frac12 + \log F(-c\sqrt n\,\sigma_n/v_{\max}),$$

    which is of order $-\lambda\log n$ and so $o(n)$;

- for parts 2 and 3, compute for which $\tau_n$ simple Pareto-tailed economies have $R_n(\tau_n) \to 0$. The threshold is of order $\sqrt{\log n}$, from the comparison of $\lambda\log(\tau_n\sqrt n)$ with $\tau_n^2/2$. Then choose Domar weights whose dominance $\delta_n$ moves the exponential threshold $\sqrt n/\delta_n$ of [tail risks along general deviation sequences](tail-risks-along-general-deviation-sequences.md) below it (part 2) or onto it (part 3, with a Pareto exponent chosen as in the source's proof).

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section V, Propositions 9 and 10 and Corollary 4, with proofs in Appendix A, Sections L–N. Pages 77–78 and 98–100.
