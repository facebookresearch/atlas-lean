# Talagrand–Chen Parisi formula for mixed spherical p-spin models

The infinite-volume quenched free energy of any mixed spherical $p$-spin model equals the infimum of the Crisanti–Sommers variational functional over all admissible overlap measures on $[0, 1]$, proved via Guerra's spherical interpolation and the Aizenman–Sims–Starr cavity scheme.

Let $\xi(t) = \sum_{p = 2}^{\infty} \beta_p^2 t^p$ be a spherical spin-glass mixture with $\beta_p \ge 0$ and $\xi(1 + \varepsilon) < \infty$ for some $\varepsilon > 0$, let $h \in \mathbb{R}$, and let $H_N(\sigma)$ be the mixed spherical spin-glass Hamiltonian on $S^{N-1}(\sqrt{N})$ with $\mathbb{E}[H_N(\sigma) H_N(\sigma')] = N \xi(\langle \sigma, \sigma'\rangle / N)$. Let $\sigma_N$ denote the uniform probability measure on $S^{N-1}(\sqrt{N})$, and define the quenched free energy

$$
F_N(\xi, h) := \frac{1}{N} \mathbb{E}\log \int_{S^{N-1}(\sqrt{N})} \exp\Bigl(H_N(\sigma) + h \sum_{i = 1}^{N} \sigma_i\Bigr)\, d\sigma_N(\sigma).
$$

**Theorem (Talagrand, 2006, Theorem 1.1; Chen, 2013, Theorem 1.1).** For every mixture $\xi$ with $\xi(1 + \varepsilon) < \infty$ (all mixtures, including odd $p$-spin terms in Chen (2013); even mixtures in Talagrand (2006)) and every external field $h \in \mathbb{R}$, the thermodynamic limit of $F_N(\xi, h)$ exists and equals the infimum of the Crisanti–Sommers spherical Parisi functional over admissible probability measures $\mathcal{M}_0([0, 1])$:

$$
\lim_{N \to \infty} F_N(\xi, h) = \inf_{\mu \in \mathcal{M}_0([0, 1])}\, \mathcal{P}_{\mathrm{CS}}(\mu).
$$

Furthermore, the infimum is attained at a unique minimizing Parisi measure $\mu_* \in \mathcal{M}_0([0, 1])$. For the pure spherical $p$-spin model ($p \ge 3$, $h = 0$) at sufficiently low temperature, $\mu_*$ is $1$-step replica symmetry breaking ($1$-RSB), matching the exact Crisanti–Sommers physics prediction and yielding the ground-state energy $-E_0(p)$ in the zero-temperature limit.

## Depends on

- [Crisanti–Sommers variational functional for mixed spherical spin glasses](crisanti-sommers-spherical-parisi-functional.md): Crisanti–Sommers spherical Parisi functional $\mathcal{P}_{\mathrm{CS}}(\mu)$
- [Aizenman–Sims–Starr extended variational cavity principle](aizenman-sims-starr-extended-variational-principle.md): Aizenman–Sims–Starr extended variational cavity lower bound
- [Talagrand's positivity principle for spin-glass overlaps](talagrand-positivity-principle.md): nonnegativity of asymptotic overlaps restricting $\mu$ to $[0, 1]$

## Proof depends on

- [Bolthausen–Sznitman invariance of Ruelle probability cascades](ruelle-cascade-bolthausen-sznitman-invariance.md): Bolthausen–Sznitman Gaussian integration over the spherical constraint
- [Aizenman–Sims–Starr extended variational cavity principle](aizenman-sims-starr-extended-variational-principle.md): spherical Aizenman–Sims–Starr lower bound via random overlap structures
- [Talagrand's positivity principle for spin-glass overlaps](talagrand-positivity-principle.md): positivity of overlaps in perturbed mixed spherical models
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian concentration of $N^{-1} \log Z_N$ around its expectation

## Expansion

Break into: (1) Guerra's spherical RSB upper bound $F_N(\xi, h) \le \mathcal{P}_{\mathrm{CS}}(\mu) + o(1)$ via Gaussian interpolation between $H_N$ and a Ruelle probability cascade with spherical Lagrange multiplier; (2) spherical Aizenman–Sims–Starr cavity step expressing $\liminf F_N$ through a random overlap structure with spherical constraint $\|\sigma\|_2^2 = N$; (3) reduction via perturbed Ghirlanda–Guerra identities, Talagrand positivity, and Panchenko ultrametricity to Ruelle probability cascades; (4) exact Gaussian evaluation matching $\inf \mathcal{P}_{\mathrm{CS}}(\mu)$ and uniqueness of the minimizer via strict convexity.

## Sources

- M. Talagrand, "Free energy of the spherical mean field model", *Probability Theory and Related Fields* 134 (2006), 339–382, Theorem 1.1, [doi:10.1007/s00440-005-0433-8](https://doi.org/10.1007/s00440-005-0433-8).
- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, Theorem 1.1, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580).
