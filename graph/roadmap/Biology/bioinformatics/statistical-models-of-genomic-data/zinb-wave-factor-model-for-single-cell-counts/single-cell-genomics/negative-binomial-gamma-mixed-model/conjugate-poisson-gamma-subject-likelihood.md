# Conjugate Poisson–gamma subject likelihood

In the [negative binomial gamma mixed
model](overdispersion-decomposition-in-the-negative-binomial-gamma-mixed-model.md), write the
negative binomial as a Poisson–gamma mixture:
$y_{ij} \mid \omega_i, \upsilon_{ij} \sim \mathrm{Poisson}(\omega_i \upsilon_{ij} c_{ij})$ with
$c_{ij} = \pi_{ij} e^{x_{ij}^T\beta}$ for library sizes $\pi_{ij} > 0$, cell-level
$\upsilon_{ij} \sim \mathrm{Gamma}(\phi, \phi)$ and subject-level
$\omega_i \sim \mathrm{Gamma}(\alpha, \lambda)$, all independent, where $\phi, \alpha, \lambda > 0$.

**Proposition.** Conditionally on positive cell-level effects
$\upsilon_i = (\upsilon_{i1}, \dots, \upsilon_{in_i})$, the likelihood of subject $i$'s counts after
integrating out $\omega_i$ is

$$\int_0^\infty \prod_{j=1}^{n_i} \frac{e^{-\omega c_{ij}\upsilon_{ij}} (\omega
c_{ij}\upsilon_{ij})^{y_{ij}}}{y_{ij}!}\, \frac{\lambda^\alpha \omega^{\alpha - 1}
e^{-\lambda\omega}}{\Gamma(\alpha)}\, d\omega = \frac{\lambda^\alpha\, \Gamma(Y_i +
\alpha)}{\Gamma(\alpha) \prod_j y_{ij}!} \prod_{j} (c_{ij}\upsilon_{ij})^{y_{ij}}\, \Big(\lambda +
\sum_j c_{ij}\upsilon_{ij}\Big)^{-(Y_i + \alpha)},$$

where $Y_i = \sum_j y_{ij}$. Moreover, $\omega_i \mid y_i, \upsilon_i \sim$
$\mathrm{Gamma}\big(\alpha + Y_i,\ \lambda + \sum_j c_{ij}\upsilon_{ij}\big)$. Setting all
$\upsilon_{ij} = 1$ gives the closed-form (negative multinomial) likelihood of the Poisson gamma
mixed model; the full NBGMM likelihood is the expectation of this expression over the
$\upsilon_{ij}$.

## Remarks

The source's claims beyond the statement above. He et al., Results ("Overview of NEBULA"): NEBULA gets its speed from an approximate analytical marginal likelihood that exploits how many cells per subject single-cell data frequently contain; this approximation, NEBULA-LN, does away with the costly two-layer high-dimensional optimization and so cuts considerably the time spent estimating overdispersions. When NEBULA-LN does not estimate the subject-level overdispersion accurately, the authors use it only for the cell-level overdispersion, and obtain the subject-level overdispersion from a fast procedure, NEBULA-HL, that uses a hierarchical likelihood (h-likelihood); since the h-likelihood optimizes a single overdispersion, NEBULA-HL needs far fewer steps to converge than the usual estimation methods. Introduction: the faster computation comes from skipping the optimization over two layers and from converging in fewer steps.

## Sources

- L. He, J. Davila-Velderrain, T. S. Sumida, D. A. Hafler, M. Kellis and A. M. Kulminski, "NEBULA is a fast negative binomial mixed model for differential or co-expression analysis of large-scale multi-subject single-cell data", Communications Biology 4 (2021), Methods "Approximation of marginal likelihood in NEBULA-LN", Eqs. (5)–(6), <https://doi.org/10.1038/s42003-021-02146-6>, PMCID PMC8155058.
