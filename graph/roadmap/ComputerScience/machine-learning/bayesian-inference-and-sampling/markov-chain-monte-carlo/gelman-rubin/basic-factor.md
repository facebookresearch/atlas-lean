# Basic potential scale reduction factor

For $m\ge 2$ chains of $n\ge 2$ retained real observations each, let $W$ be the within-chain mean square and $\widehat\sigma^2$ the Gelman–Rubin variance estimate. For $W>0$ the basic potential scale reduction factor is

$$\widehat R_{\mathrm{basic}}=\sqrt{\frac{\widehat\sigma^2}{W}}.$$

## Depends on

- [Gelman–Rubin variance estimate](variance-estimate.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Sources

- D. Vats and C. Knudson, [*Revisiting the Gelman-Rubin Diagnostic*](https://arxiv.org/pdf/1812.09384v3), arXiv:1812.09384v3 (2020), §3.1, p. 7, definitions before (2) and formulas (3)–(4) for the basic factor (their $s^2$ is $W$). Journal edition: [Statistical Science 36 (2021), 518–529](https://doi.org/10.1214/20-STS812) (not read; unverified).
- A. Vehtari, A. Gelman, D. Simpson, B. Carpenter and P.-C. Bürkner, [*Rank-normalization, folding, and localization: An improved $\widehat R$ for assessing convergence of MCMC*](https://arxiv.org/pdf/1903.08008v5), arXiv:1903.08008v5 (2021), §3.1, pp. 5–6, (1)–(4) for the same formula applied to chains after splitting. The arXiv listing states the paper was published in Bayesian Analysis (arXiv:1903.08008v5, listing read 2026-12-19). Journal edition: [Bayesian Analysis 16 (2021)](https://doi.org/10.1214/20-BA1221) (not read; unverified).
