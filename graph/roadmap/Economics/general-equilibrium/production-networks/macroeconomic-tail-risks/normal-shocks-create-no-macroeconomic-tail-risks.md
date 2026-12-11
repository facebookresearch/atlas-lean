# Normal shocks create no macroeconomic tail risks

Let $\epsilon_1, \dots, \epsilon_n$ be independent standard normal variables, let $v \in \mathbb{R}^n$ with $v \ne 0$, and let $y = \sum_iv_i\epsilon_i$ with $\sigma = \|v\|$.

**Theorem.** $\Pr(y < -\tau\sigma) = \Phi(-\tau)$ for every $\tau > 0$, so $R(\tau) = 1$. Consequently, when microeconomic shocks are normal, no sequence of economies exhibits macroeconomic tail risks: $R_n(c\sqrt n) = 1$ for every $n$ and $c > 0$.

**Proof.** A linear combination of independent normal variables is normal, so $y$ is normal with mean $0$ and variance $\sum_iv_i^2 = \sigma^2$, and $y/\sigma$ is standard normal. Hence $\Pr(y < -\tau\sigma) = \Phi(-\tau)$. The conclusion for sequences follows by [aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md), since the Domar weights are positive. ∎

## Depends on

- [Macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md)

## Proof depends on

- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section III.A, Proposition 4, with its proof in Appendix A, Section D. Pages 65–66 and 89.
