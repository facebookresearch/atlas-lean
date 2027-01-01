# Single-positive pool detection under dilution

This page is about pooled RT-qPCR testing when mixing samples dilutes their viral load. It asks how likely a pool that holds exactly one infected sample is to test positive, and how this chance depends on the pool size.

**Dilution model.** Form a pool of $N$ samples. Model the pool's RT-qPCR cycle threshold ($C_t$ value) as $Y^{(N)} = \min\bigl(\log_2 N - \log_2 \sum_{j=1}^N Z_jC_j,\ c_{\mathrm{cens}}\bigr) + \epsilon$, with $Z_j$ i.i.d. Bernoulli$(p)$ infection indicators, $C_j$ i.i.d. viral loads of infected samples, censoring (positivity) threshold $c_{\mathrm{cens}}$ and Gaussian measurement error $\epsilon$. Here $\log_2$ is the base-2 logarithm and $C$ is a random variable with the common law of the $C_j$, the viral load of an infected sample. With measurement error neglected ($\epsilon = 0$), the pool is detected (tests positive) when $\log_2 N - \log_2 \sum_{j=1}^N Z_jC_j \le c_{\mathrm{cens}}$. Write $\Phi(c^{(N)}_{\mathrm{cens}})$ for the probability that a pool of size $N$ with a single infected sample is detected, and $1 - \Phi(c^{(N)}_{\mathrm{cens}})$ for its false-negative risk.

**Proposition.** Neglecting measurement error, a pool containing a single infected sample is detected with probability

$$
\Phi\bigl(c_{\mathrm{cens}}^{(N)}\bigr) = \mathbb{P}\bigl[-\log_2 C \le c_{\mathrm{cens}} - \log_2 N\bigr],
$$

so the false-negative risk $1 - \Phi(c^{(N)}_{\mathrm{cens}})$ grows with $N$.

## Remarks

The source's claims beyond the statement above. Since viral loads of infected individuals span several orders of magnitude, the measured load of a pool is expected to be essentially the largest individual load diluted by $N$, so the measured viral concentration of a pooled sample cannot be used to estimate the number of infected individuals in the pool (Section IV, "The number of infected individuals in pools cannot be recovered").

## Sources

- Vincent Brault, Bastien Mallein and Jean-François Rupprecht, "Group testing as a strategy for COVID-19 epidemiological monitoring and community surveillance", *PLOS Computational Biology* 17 (2021), e1008726, <https://doi.org/10.1371/journal.pcbi.1008726>. Preprint version: arXiv:2005.06776 (2020), Section II (pooled $C_t$ model), Section IV.B, the formula for $\Phi(c^{(N)}_{\mathrm{cens}})$, <https://doi.org/10.48550/arXiv.2005.06776>.
