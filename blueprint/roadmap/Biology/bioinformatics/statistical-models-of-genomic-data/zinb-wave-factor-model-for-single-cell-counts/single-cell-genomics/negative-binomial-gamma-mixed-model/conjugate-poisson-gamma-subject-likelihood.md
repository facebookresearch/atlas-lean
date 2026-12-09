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

The source's claims beyond the statement above. He et al., Results ("Overview of NEBULA"): "NEBULA achieves its speed gain by introducing an approximate analytical marginal likelihood derived by leveraging the fact that single-cell data often include a large number of cells for each subject. This approximation, referred to as NEBULA-LN, eliminates the computationally demanding two-layer high-dimensional optimization procedure, and therefore substantially reduces the computational time for estimating the overdispersions. For situations in which NEBULA-LN fails to achieve accurate estimates of the subject-level overdispersion, we use NEBULA-LN to estimate only the cell-level overdispersion and implemented a fast estimation procedure, referred to as NEBULA-HL, based on a hierarchical likelihood (h-likelihood) for estimating the subject-level overdispersion. As only one overdispersion is optimized in the h-likelihood, NEBULA-HL converges in much fewer steps than standard estimation methods." Introduction: "The improvement of computational efficiency is achieved by avoiding the two-layer optimization and converging within fewer steps."

## Sources

- L. He, J. Davila-Velderrain, T. S. Sumida, D. A. Hafler, M. Kellis and A. M. Kulminski, "NEBULA is a fast negative binomial mixed model for differential or co-expression analysis of large-scale multi-subject single-cell data", Communications Biology 4 (2021), Methods "Approximation of marginal likelihood in NEBULA-LN", Eqs. (5)–(6), <https://doi.org/10.1038/s42003-021-02146-6>, PMCID PMC8155058.
