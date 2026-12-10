# Interconnections and tail comovements

In the economy of [aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md), let $\hat x_i = \log x_i$ be the log output of sector $i$, with $\hat\sigma_i = \operatorname{stdev}(\hat x_i)$. The *tail comovement* at $\tau > 0$ is

$$C(\tau) = \Pr\bigl(\hat x_i < E\hat x_i - \tau\hat\sigma_i \text{ for all } i \bigm| y < -\tau\sigma\bigr).$$

Of two economies with the same Domar weights and Leontief inverses $\mathcal L$ and $\mathcal L'$, the second is *more interconnected* if $\mathcal L' = B\mathcal L$ for some stochastic matrix $B$, that is, one that is nonnegative with unit row sums.

**Theorem.**

1. If an economy is more interconnected than another with the same Domar weights and the same shock distribution, then $C'(\tau) \ge C(\tau)$ for every $\tau > 0$.
2. For two sequences of economies with identical Domar weights, where each economy of the first sequence is more interconnected than the corresponding one of the second, $\liminf_n C_n(\tau_n)/C'_n(\tau_n) \ge 1$ for every sequence $(\tau_n)$, where the first sequence's comovements are written $C_n$.

## Depends on

- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)

## Proof depends on

- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)

## Proof sketch

A proof must:

- derive sectoral log outputs from the equilibrium, $\hat x_i = \log v_i + \sum_j\ell_{ij}\epsilon_j$ up to constants, and the volatilities $\hat\sigma_i = \|\ell_{i\cdot}\|$;
- show that premultiplying $\mathcal L$ by a stochastic matrix makes each standardized sectoral output a convex combination of the others' shock exposures. Conditional on the aggregate event, which is the same in both economies because the Domar weights agree, this makes the joint event at least as likely;
- for part 2, apply part 1 economy by economy.

This page states the comparison of tail comovements for every $\tau > 0$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section IV, equation (9), Definition 6, Proposition 8 and Corollary 3, with proofs in Appendix A, Sections J–K. Pages 74–77 and 95–98.
