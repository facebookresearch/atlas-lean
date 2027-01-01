# Negative binomial clone sizes under consecutive seeding

**Model.** A primary tumour contains $N$ clones of constant size. Cells of clone $i$ arrive at a metastatic site as a Poisson process of rate $\lambda_i$, starting at time $0$ with an empty site. Each arriving cell founds an independent linear birth–death process with division rate $b$ and death rate $d$, $b > d > 0$, the same for all clones (neutral diversity). Write

$$k_i = \frac{\lambda_i}{b}, \qquad \rho = 1 - \frac{d}{b}, \qquad r = b - d, \qquad k = \sum_{i=1}^{N} k_i,$$

the seeding influx of clone $i$ per cell generation, the probability that a seeded lineage survives, the net growth rate, and the total influx.

**Mean.** The expected number $\bar y_i(t)$ of clone-$i$ cells solves $\bar y_i' = r\bar y_i + \lambda_i$, $\bar y_i(0) = 0$, so

$$\bar y_i(t) = \frac{k_i}{\rho}\bigl(e^{rt}-1\bigr).$$

**Distribution.** The clone size $y_i(t)$ is negative binomial,

$$\Pr\bigl(y_i(t) = m\bigr) = \frac{\Gamma(m+k_i)}{\Gamma(k_i)\, m!}\, q(t)^{k_i}\bigl(1-q(t)\bigr)^{m}, \qquad q(t) = \frac{k_i}{\bar y_i(t) + k_i} = \frac{\rho}{\rho + e^{rt} - 1},$$

for $m = 0, 1, 2, \dots$; the success probability $q(t)$ is the same for every clone. The clone sizes $y_1(t), \dots, y_N(t)$ are independent.

**Readings.** Each seeding rate $\lambda_i$ is positive. The interarrival times and lineage sizes, taken together for each clone, are independent across clones. The [fixed-time model](is-clonal-seeding.md) specifies no trajectory for a lineage. At each $t\ge 0$, conditional on the arrival times of clone $i$, the lineages founded by then have independent sizes at $t$, each with [Kendall's law](../../../Probability/branching-processes/linear-birth-death-process/prob.md) at its age. The survival interpretation of $\rho$ refers to the [limiting extinction probability](../../../Probability/branching-processes/linear-birth-death-process/tendsto-extinction-prob-of-lt.md) $1-\rho=d/b$ for a single birth–death process.

The [clone size](clone-size.md) $y_i(t)$ is the sum of those sizes and is integrable. The only clone-specific parameter in its unconditional [negative binomial law](../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/negative-binomial/neg-binomial-pmf.md) is the shape $k_i=\lambda_i/b$, a positive real number that need not be an integer.

## Proof sketch

This is the classical birth–death–immigration process. Its probability generating function $G(z,t) = \mathbb{E}\, z^{y_i(t)}$ satisfies a linear first-order partial differential equation whose solution is $G = \bigl(q/(1-(1-q)z)\bigr)^{k_i}$ with $q$ as above, the generating function of a negative binomial law with shape $k_i = \lambda_i/b$. The mean $k_i(1-q)/q$ equals $\bar y_i(t)$. Independence across clones holds because the immigration streams are independent Poisson processes and every lineage evolves independently.

## Sources

- A. Heyde, J. G. Reiter, K. Naxerova and M. A. Nowak, "Consecutive seeding and transfer of genetic diversity in metastasis", Proceedings of the National Academy of Sciences of the USA (2019), Model Formulation and Results, Eqs. [1] and [2], and SI Appendix, <https://doi.org/10.1073/pnas.1819408116>, PMCID PMC6628640.
- D. G. Kendall, "On the generalized birth-and-death process", Annals of Mathematical Statistics (1948) (birth–death–immigration process; background).
