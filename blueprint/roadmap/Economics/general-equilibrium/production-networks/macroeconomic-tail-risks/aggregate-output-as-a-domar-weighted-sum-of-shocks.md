# Aggregate output as a Domar-weighted sum of shocks

In the economy of [macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md), take the normalization constants

$$\zeta_i = (1-\mu)^{-(1-\mu)}\prod_{j=1}^n(\mu a_{ij})^{-\mu a_{ij}},$$

with the convention $0^0 = 1$. Let $\mathcal L = (I - \mu A)^{-1}$ be the Leontief inverse, with entries $\ell_{ji}$.

**Theorem.** In the competitive equilibrium,

$$y = \log(\mathrm{GDP}) = \sum_{i=1}^n v_i\,\epsilon_i, \qquad v_i = \frac{p_ix_i}{\mathrm{GDP}} = \sum_{j=1}^n\beta_j\,\ell_{ji}.$$

When $\mu = 0$, the Domar weights are $v_i = \beta_i$. A *simple economy* has $\mu = 0$ and $\beta_i = 1/n$, so that $y = \frac1n\sum_i\epsilon_i$.

## Depends on

- [Macroeconomic tail risk of a multisector economy](macroeconomic-tail-risk-of-a-multisector-economy.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- solve the competitive equilibrium with the wage as numeraire. Cost minimization gives log prices $\log p = -\mathcal L\,\epsilon$ up to constants, which the choice of $\zeta_i$ sets to zero;
- obtain GDP as the real wage, $\log\mathrm{GDP} = -\sum_i\beta_i\log p_i$ with the household's ideal price index;
- obtain the sales shares from market clearing, $p_ix_i = \beta_i\mathrm{GDP} + \mu\sum_ja_{ji}p_jx_j$, so that $v^{\top} = \beta^{\top}\mathcal L$.

Invertibility of $I - \mu A$ follows from $\mu < 1$ and the unit row sums of $A$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section I, Proposition 1, equations (2)–(3) and footnote 9, with its proof in Appendix A, Section A. Pages 60–61 and 86–87.
