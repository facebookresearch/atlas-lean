# Rare-strain invasion criterion in consumer-resource models

**Model.** Finitely many strains $\sigma$ with abundances $N_\sigma \ge 0$ interact through finitely many chemical species $x_i$ (nutrients or toxins), whose concentrations are real, according to

$$\frac{dN_\sigma}{dt} = N_\sigma\big(\lambda_\sigma(N,x) - \delta_\sigma\big), \qquad \frac{dx_i}{dt} = g_i(N,x) - \sum_\sigma N_\sigma\, d_{i\sigma}(N,x),$$

where $\lambda_\sigma$ is the per capita growth rate, $\delta_\sigma > 0$ the dilution rate, $g_i$ the net influx or production rate of species $i$ and $d_{i\sigma}$ its uptake rate by strain $\sigma$, all continuously differentiable.

**Criterion.** Let $(N_\sigma^*)_{\sigma \ne \tau}, x^*$ be an equilibrium of the resident system (all strains other than $\tau$) that is hyperbolic and locally asymptotically stable relative to nonnegative strain abundances. Local asymptotic stability here means: the state is an allowed equilibrium, it is Lyapunov stable, and from every allowed state close enough to it a forward solution exists and every forward solution converges to it. Then the full state with $N_\tau = 0$ is an equilibrium of the full system. Relative to nonnegative strain abundances, it is not Lyapunov stable if

$$\lambda_\tau\big((N_\sigma^*)_{\sigma \ne \tau}, N_\tau = 0, x^*\big) > \delta_\tau,$$

and it is locally asymptotically stable if the reverse strict inequality holds. Nothing is concluded at equality.

## Sources

- E. Bakkeren, V. Piskovsky, M. N. Y. Lee, M. T. Jahn, K. R. Foster, "Strain displacement in microbiomes via ecological competition", Nature Microbiology 10 (2025), 3122, Results Eqs. (1)–(2) with Theorem 1 of the Supplementary Information, and Methods Eq. (3), <https://doi.org/10.1038/s41564-025-02162-w>, PMCID PMC12669036.
