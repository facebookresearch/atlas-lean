# Reproduction number and final size under preventive edge dropping

**Model.** Individuals form a configuration-model network on $N$ vertices whose degree $D$ has distribution $(p_k)$, mean $\mu_D$, variance $\sigma_D^2$, bounded support and probability generating function $f_D(s) = \sum_k p_k s^k$. An infectious individual infects each susceptible neighbour at rate $\beta$ along their shared edge and recovers at rate $\gamma$; each susceptible drops each edge to an infectious neighbour at rate $\omega$, independently. Initially, individuals are either susceptible or infectious. The final-size formula below is for the limit of a vanishing initial infected stub fraction.

**Basic reproduction number (2.1).**

$$R_0 = \frac{\beta}{\beta + \gamma + \omega}\left(\mu_D + \frac{\sigma_D^2}{\mu_D} - 1\right).$$

The first factor is the probability that an infective transmits across a given edge before it recovers or the neighbour drops the edge; the second is the mean excess degree $\mathbb{E}[\tilde D] - 1$ of the size-biased neighbour degree $P(\tilde D = k) = k p_k / \mu_D$. $R_0$ is strictly decreasing in $\omega$ when $\beta > 0$ and $P(D \ge 2) > 0$; otherwise $\beta$ or the mean excess degree $\mathbb E[D(D-1)]/\mu_D$ vanishes and $R_0 = 0$ for every $\omega$.

**Final size (Proposition 5.1(b)).** If $R_0 > 1$, the fraction ultimately infected in the large-population deterministic limit of a major outbreak is

$$\rho = 1 - f_D(s), \qquad (\beta + \omega + \gamma)\, s - (\omega + \gamma) = \frac{\beta}{\mu_D} f_D'(s),$$

where $s$ is the unique solution in $[0, 1)$.

**Equivalence with increased recovery.** For the same initial susceptible and infective fractions by degree, the total susceptible fraction in the deterministic limit is $f_{D_\varepsilon}(\theta(t))$, as defined below. It depends on $\gamma$ and $\omega$ only through $\gamma+\omega$, so it coincides with that of the model without dropping and with recovery rate $\gamma+\omega$. The basic reproduction number, Malthusian growth rate and deterministic final size also coincide. The infective trajectory and central-limit fluctuations can differ.

## Expansion

Track $\theta(t)$, the probability that a given edge has not transmitted infection to a fixed susceptible endpoint. Along an edge to an infectious neighbour, transmission competes with recovery and dropping, and both recovery and dropping simply end the edge's capacity to transmit. For the time-dependent limit, let $\varepsilon_k$ be the initial fraction of the population that is infectious and has degree $k$, with $\sum_k k\varepsilon_k>0$, and set $f_{D_\varepsilon}(s)=\sum_k(p_k-\varepsilon_k)s^k$. The total susceptible fraction is $f_{D_\varepsilon}(\theta(t))$, where $\theta(0)=1$ and $\dot\theta=\beta f'_{D_\varepsilon}(\theta)/\mu_D-(\beta+\gamma+\omega)\theta+\gamma+\omega$ (Eqs. (5.3), (5.12) and (5.18)–(5.21)); $\gamma$ and $\omega$ enter only as a sum. The final-size formula above takes the limit of final sizes as the initially infected stub fraction tends to zero (Proposition 5.1(b)); convexity of $f_D'$ gives uniqueness in $[0, 1)$ when $R_0 > 1$. Laws of large numbers and functional central limit theorems for the full process follow from an effective-degree formulation and the theory of density-dependent population processes, for both the Molloy–Reed and Newman–Strogatz–Watts versions of the configuration model.

## Sources

- F. Ball, T. Britton, K. Y. Leung, D. Sirl, "A stochastic SIR network epidemic model with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951, Equations (2.1), (5.3), (5.12), (5.18)–(5.21), (5.23), (5.28)–(5.31), Proposition 5.1, Remark 5.3, <https://doi.org/10.1007/s00285-019-01329-4> (PMC6469721).
