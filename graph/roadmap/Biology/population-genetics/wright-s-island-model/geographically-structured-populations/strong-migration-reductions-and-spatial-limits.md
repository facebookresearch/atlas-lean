# Strong-migration reductions and spatial limits

When migration is strong compared with drift, a structured population drifts like a single panmictic population. Nagylaki (1980, abstract) proved, for a fixed ergodic but otherwise arbitrary migration pattern with mutation rates and selection coefficients proportional to $1/N_T$, that as the total population number $N_T \to \infty$ the deme frequencies converge to their average with respect to the stationary distribution of the backward migration matrix, and that this average follows the panmictic mutation–selection diffusion with the selection intensities averaged in the same way and an effective population number $N_e \le N_T$, with $N_e = N_T$ exactly when migration does not alter the deme sizes. With genic selection in Wright's island model, Cherry and Wakeley (2003, abstract) relate the subdivided population to a panmictic Wright–Fisher population with a larger effective size and a smaller effective selection coefficient whose product is unchanged.

In the structured diffusion with migration rates multiplied by a large factor $\lambda$, the deme frequencies are pulled towards their weighted average, and the candidate one-dimensional limit for $\bar x = \sum_iw_ix_i$, with $w$ the stationary law of the backward migration chain, has drift $\sum_iw_i\beta_i(\bar x)$ and diffusion coefficient $\sum_iw_i^2\bar x(1 - \bar x)/\kappa_i$, obtained by evaluating the drift and the quadratic-variation rate of $\bar x$ at the equal-frequency configuration.

For populations in a spatial continuum the limits are stochastic partial differential equations, not the deterministic Fisher–KPP equation. Biswas, Etheridge and Klimek (2021, Section 1, equations (1.1), (1.2)) obtain, for selection fluctuating between two environments, a one-dimensional limit that coincides, up to constants, with the equation $dw = \frac12\Delta w\,dt + s^2w(1 - w)(1 - 2w)\,dt + \sqrt{w(1 - w)}\,W(dt, dx) + \sqrt2\,sw(1 - w)\,\tilde W(dt, dx)$ with space-time white noise $W$ for genetic drift and an independent noise $\tilde W$, white in time but possibly coloured in space, for the environmental fluctuations. In the scaling limit of the spatial Lambda–Fleming–Viot process in dimension at least two (their Theorem 4.6, equations (4.4)–(4.5)), only the genetic-drift term $\sqrt{w(1 - w)}\,W(dt, dx)$ disappears: the limit keeps the Laplacian, the deterministic cubic term $s^2w(1 - w)(1 - 2w)$ and the environmental noise term, now driven by spatially coloured noise.

## Depends on

- [Diffusion approximation for a population of finitely many demes](finite-deme-diffusion.md)
- [Conserved frequency for irreducible migration](conserved-frequency-for-irreducible-migration.md)
- [Census weights and migration balance](census-weights-and-migration-balance.md)
- [Zero migration drift of a weighted frequency](zero-migration-drift.md)
- [Time-integrated environmental noise](time-integrated-environmental-noise.md)

## Expansion

1. Define the finite-deme diffusion with migration rates multiplied by $\lambda$ and the other coefficients held fixed.
2. Prove that, as $\lambda\to\infty$, the stationary-weighted frequency converges to the one-dimensional diffusion with the averaged drift and quadratic-variation rate, and that the differences between deme frequencies vanish. Specify the convergence mode and account for unequal initial deme frequencies.
3. Derive the effective population size and effective genic selection coefficient for Wright's island model in this limit, including the invariance of their product.
4. Prove tightness and identify the subsequential limits of the rescaled, locally averaged spatial process. In dimension one, identify each limit as a weak solution driven by independent genetic-drift and environmental noises; distinguish this identification from uniqueness, which the source establishes only for a separate one-dimensional model with two space-time white noises, outside the bounded-kernel formulation linked here. In dimensions $d\ge2$, establish uniqueness and convergence and identify the weak SPDE, in which the genetic-drift noise disappears while the environmental noise, Laplacian, and cubic reaction remain. The linked martingale formulation specifies the drift and variance but does not prove these convergence and representation results. Record separately that deleting both noise terms in the normalized equation gives the deterministic reaction–diffusion equation with reaction $s^2w(1-w)(1-2w)$, which changes sign at $w=1/2$ when $s\ne0$ and is not the logistic Fisher–KPP reaction. Any comparison with Fisher–KPP travelling waves is a separate statement.

## Proof depends on

- [Test-function error from local ball averaging](local-average-test-function-error.md)
- [Martingale formulation of the spatial limit with fluctuating selection](spatial-limit-martingale-problem.md)

## Sources

- T. Nagylaki, The strong-migration limit in geographically structured populations, J. Math. Biol. 9 (1980), 101–114, abstract. <https://doi.org/10.1007/BF00275916>
- J. L. Cherry and J. Wakeley, A diffusion approximation for selection and drift in a subdivided population, Genetics 163 (2003), 421–428, abstract. <https://doi.org/10.1093/genetics/163.1.421>
- N. Biswas, A. M. Etheridge and A. Klimek, The spatial Lambda-Fleming-Viot process with fluctuating selection, Electron. J. Probab. 26 (2021), 1–51; Section 1, equations (1.1)–(1.2) and Theorem 4.6 in the numbering of the arXiv version, arXiv:1802.08188v2. <https://doi.org/10.1214/21-EJP593>
