# Kalman filter and smoother for pool frequencies

This page computes, for the linear-Gaussian model of pool allele frequencies along a chromosome, the conditional law of each block's frequency. It does this given the reads up to that block and given the reads of the whole chromosome, by a forward and a backward recursion.

A pool of $N$ haploid segregants from a cross between two parental strains is sequenced. Divide a chromosome into blocks $i = 1, \dots, L$ small enough that the probability $r \in (0, \tfrac12)$ of an odd number of crossovers between adjacent blocks in one individual is effectively the probability of one crossover, and let $x_i$ be the fraction of the pool carrying the first parent's allele in block $i$. The linear-Gaussian model is $x_{i+1} = (1 - 2r)\,x_i + r + w_i$ with $w_i \sim \mathcal N\big(0, r(1-r)/N\big)$, whose stationary law is $\mathcal N\big(\tfrac12, \tfrac1{4N}\big)$, together with the observations $y_i = x_i + v_i$ with $v_i \sim \mathcal N(0, 1/(4 d_i))$. Here $d_i$ is the number of informative reads in block $i$, $y_i$ is the fraction of them that show the first parent's allele, and $\mathcal N(m, s^2)$ is the normal law with mean $m$ and variance $s^2$. The filtered law of $x_i$ is its conditional law given $y_1, \dots, y_i$, with mean $\mu_i$ and variance $\sigma_i^2$, and $\mu_0$, $\sigma_0^2$ are the mean and variance before any observation. The smoothed law of $x_i$ is its conditional law given $y_1, \dots, y_L$. The predicted variance $P_{i-1}$ and the gain $K_i$ are given by the formulas below.

**Theorem.** For the linear-Gaussian model with observation variance $1/(4 d_i)$, the filtered laws $x_i \mid y_1, \dots, y_i \sim \mathcal N(\mu_i, \sigma_i^2)$ satisfy $\mu_0 = \tfrac12$, $\sigma_0^2 = \tfrac1{4N}$ and
$$P_{i-1} = (1-2r)^2 \sigma_{i-1}^2 + \frac{r(1-r)}{N}, \quad K_i = \frac{P_{i-1}}{P_{i-1} + 1/(4d_i)}, \quad \mu_i = (1-2r)\mu_{i-1} + r + K_i\big(y_i - (1-2r)\mu_{i-1} - r\big), \quad \sigma_i^2 = (1 - K_i) P_{i-1},$$
and the Rauch–Tung–Striebel backward recursion gives the smoothed laws $x_i \mid y_1, \dots, y_L$. Blocks without reads ($d_i = 0$) have $K_i = 0$.

## Depends on

- [Kalman filter step](../../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/step.md): the filtering recursion
- [Stationary law of the Gaussian AR(1) pool model](stationary-law-of-the-gaussian-ar-1-pool-model.md)
- [Gaussian read model with variance at most 1/(4d_i)](gaussian-read-model-with-variance-at-most-1-4d-i.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md): the filtered laws

## Expansion

The continuous model removes the $O(N^2 L)$ cost of forward–backward recursions over $N + 1$ discrete states, so inference time no longer depends on the pool size; Edwards and Gifford (MULTIPOOL) use the discrete chain for small pools and the Kalman version for large ones.

## Sources

- M. D. Edwards, D. K. Gifford, "High-resolution genetic mapping with pooled sequencing", BMC Bioinformatics 13 (Suppl. 6) (2012), S8, <https://doi.org/10.1186/1471-2105-13-s6-s8> (PMC3358661), Methods, "Inference: continuous approximation".
