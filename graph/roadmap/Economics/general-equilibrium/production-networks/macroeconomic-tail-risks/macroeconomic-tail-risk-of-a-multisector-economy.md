# Macroeconomic tail risk of a multisector economy

An economy has $n$ competitive sectors, each producing one good from labor and the other goods with the Cobb–Douglas technology

$$x_i = \Xi_i\, \zeta_i\, l_i^{1-\mu} \Bigl(\prod_{j=1}^n x_{ij}^{a_{ij}}\Bigr)^{\mu},$$

where $\mu \in [0,1)$ is the share of intermediate goods, $\zeta_i > 0$ is a normalization constant, $\Xi_i$ is a Hicks-neutral productivity shock, and the input–output matrix $A = (a_{ij})$ has $a_{ij} \ge 0$ and $\sum_j a_{ij} = 1$ for every $i$. The microeconomic shocks $\epsilon_i = \log \Xi_i$ are independent and identically distributed, symmetric about $0$, with full support on $\mathbb{R}$ and standard deviation $1$. A representative household supplies one unit of labor inelastically and has utility $\sum_i \beta_i \log c_i$ with $\beta_i > 0$ and $\sum_i \beta_i = 1$. A competitive equilibrium consists of prices and quantities at which the household maximizes utility, each sector maximizes profit at the given prices and wage, and all markets clear. *Aggregate output* $y = \log(\mathrm{GDP})$ is the logarithm of equilibrium value added, and $\sigma = \operatorname{stdev}(y)$.

- The economy exhibits *macroeconomic tail risks* if $R(\tau) \to 0$ as $\tau \to \infty$, where

    $$R(\tau) = \frac{\log \Pr(y < -\tau \sigma)}{\log \Phi(-\tau)}$$

    is the tail ratio of aggregate output; it equals the [tail ratio](../../../../Probability/infinite-divisibility-regular-variation/normal-tail-comparisons/tail-ratio-and-tail-risk.md) $r_y(\tau)$ whenever $\mathbb E[y] = 0$.

- For a sequence of such economies indexed by the number of sectors $n$, with aggregate outputs $y_n$ and volatilities $\sigma_n = \operatorname{stdev}(y_n)$, let $R_n(\tau) = \log \Pr(y_n < -\tau\sigma_n) / \log \Phi(-\tau)$. The sequence *exhibits macroeconomic tail risks* if $R_n(c\sqrt n) \to 0$ as $n \to \infty$ for every $c > 0$.

Proposition 1 of the source expresses aggregate output through the sectors' Domar weights, and its Proposition 3 motivates the scaling $\tau_n = c\sqrt n$; this page states neither result.

## Depends on

- [Tail ratio and tail risk of a random variable](../../../../Probability/infinite-divisibility-regular-variation/normal-tail-comparisons/tail-ratio-and-tail-risk.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section I (the economy, Proposition 1 and the Domar weights), Section II.A (equation (4), Definitions 1 and 2) and Section II.B (the tail ratios $R_n(\tau_n)$ and Definition 3).
