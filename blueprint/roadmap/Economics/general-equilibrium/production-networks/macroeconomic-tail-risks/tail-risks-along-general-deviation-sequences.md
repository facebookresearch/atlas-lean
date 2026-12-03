# Tail risks along general deviation sequences

For a sequence of economies with tail ratios $R_n$, as in [macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md), and a sequence $\tau_n \to \infty$, the sequence *exhibits macroeconomic tail risks with respect to $(\tau_n)$* if $R_n(\tau_n) \to 0$. Given two sequences with tail ratios $R_n$ and $\bar R_n$:

- $R_n$ exhibits *weakly more* macroeconomic tail risks than $\bar R_n$ if, for every $\tau_n \to \infty$, $\bar R_n(\tau_n) \to 0$ implies $R_n(\tau_n) \to 0$;
- it exhibits *strictly more* if, in addition, some $\tau^*_n \to \infty$ has $R_n(\tau^*_n) \to 0$ while $\bar R_n(\tau^*_n)$ does not tend to $0$.

Let $\delta_n$ be the sectoral dominance of [sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md).

**Theorem.**

1. With normal shocks, no sequence exhibits macroeconomic tail risks with respect to any $(\tau_n)$.
2. With exponential-tailed shocks, a sequence exhibits macroeconomic tail risks with respect to $(\tau_n)$ if and only if $\delta_n\tau_n/\sqrt n \to \infty$.
3. With super-exponential shocks of shape $\alpha \in (1, 2)$, a sequence exhibits macroeconomic tail risks with respect to $(\tau_n)$ if $\delta_n\tau_n^{2/\alpha - 1}/\sqrt n \to \infty$.
4. With exponential-tailed shocks, a sequence with dominance $\delta_n$ exhibits strictly more macroeconomic tail risks than one with dominance $\bar\delta_n$ if and only if $\delta_n/\bar\delta_n \to \infty$.

## Depends on

- [Macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md)
- [Sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md)

## Proof depends on

- [Normal shocks create no macroeconomic tail risks](normal-shocks-create-no-macroeconomic-tail-risks.md)
- [Sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md)
- [Super-exponential shocks and tail risks](super-exponential-shocks-and-tail-risks.md)

## Proof sketch

A proof must:

- for part 1, use [normal shocks create no macroeconomic tail risks](normal-shocks-create-no-macroeconomic-tail-risks.md), where $R_n \equiv 1$;
- for parts 2 and 3, redo the bounds of [sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md) and [super-exponential shocks and tail risks](super-exponential-shocks-and-tail-risks.md) at deviation $\tau_n$ instead of $c\sqrt n$. For example, the exponential lower bound gives $\log\Pr \gtrsim -\gamma\tau_n\sqrt n/\delta_n$ against $\log\Phi(-\tau_n) \sim -\tau_n^2/2$;
- for part 4, combine part 2 for both sequences and construct $\tau^*_n$ between the two thresholds $\sqrt n/\delta_n$ and $\sqrt n/\bar\delta_n$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section III.E, Proposition 7, Definition 5 and Corollary 2, with proofs in Appendix A, Sections H–I. Pages 72–73 and 93–95.
