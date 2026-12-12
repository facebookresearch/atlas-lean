# Spike-and-slab variational ELBO for genome-wide regression

**Model.** Let $y \in \mathbb R^N$ be a covariate-adjusted phenotype and $X \in \mathbb R^{N \times M}$ a covariate-adjusted genotype matrix. Take

$$y \mid \beta \sim \mathcal N(X\beta, \sigma_e^2 I_N), \qquad \beta_j \overset{\text{iid}}{\sim} (1 - p_0)\, \mathcal N(0, \sigma^2) + p_0\, \delta_0 ,$$

with noise variance $\sigma_e^2 > 0$, a spike-and-slab prior with spike probability $p_0 \in (0,1)$ and slab variance $\sigma^2 > 0$, and the fully factorized spike-and-slab variational family

$$q(\beta) = \prod_{j=1}^M q_j(\beta_j), \qquad q_j = \psi_j\, \delta_0 + (1 - \psi_j)\, \mathcal N(\mu_j, s_j^2),$$

with $\psi_j \in (0,1)$, $\mu_j \in \mathbb R$, $s_j > 0$.

**Proposition (KL term).** For each $j$, with $p_j = (1 - p_0)\, \mathcal N(0, \sigma^2) + p_0\, \delta_0$ the prior of $\beta_j$, the factor $q_j$ is admissible for $p_j$ (a probability measure with finite second moment, absolutely continuous with respect to $p_j$, whose log-likelihood ratio against $p_j$ is $q_j$-integrable), $\mathrm{KL}(q_j \,\|\, p_j)$ is finite, and

$$\mathrm{KL}(q_j \,\|\, p_j) = \psi_j \log\frac{\psi_j}{p_0} + (1 - \psi_j)\log\frac{1 - \psi_j}{1 - p_0} + (1 - \psi_j)\cdot\frac12\Big(\frac{\mu_j^2 + s_j^2}{\sigma^2} - 1 - \log\frac{s_j^2}{\sigma^2}\Big),$$

the Bernoulli divergence of the spike weights plus the slab weight times the Gaussian divergence $\mathrm{KL}(\mathcal N(\mu_j, s_j^2) \,\|\, \mathcal N(0, \sigma^2))$.

**ELBO.** Consequently the evidence lower bound is

$$\mathcal L(\psi, \mu, s) = -\frac{1}{2\sigma_e^2}\, \mathbb E_q\|y - X\beta\|^2 - \frac N2 \log(2\pi\sigma_e^2) - \sum_{j=1}^M \mathrm{KL}(q_j \,\|\, p_j).$$

## Expansion

Statement prerequisites:

- [Mean-field evidence lower bound](elbo.md)
- [Two-Gaussian mixture prior on a SNP effect](mixture-prior.md): with $v_2 = 0$

## Sources

- H. Loya, G. Kalantzis, F. Cooper and P. F. Palamara, "A scalable variational inference approach for increased mixed-model association power", Nature Genetics (2025), Methods ("Bayesian regression with spike-and-slab prior", Eqs. (1)–(4); "Test statistics calculation", Eqs. (5)–(8)), <https://doi.org/10.1038/s41588-024-02044-7>, PMCID PMC11821521.
