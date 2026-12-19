# Poisson-mixture limit of the chemical master equation under slow promoter kinetics

**Setting.** A gene regulatory [network](network.md) has $N$ genes whose promoters jointly take $L$ configurations $d \in \{0, \dots, L-1\}$ (each promoter bound or unbound by transcription-factor multimers), protein copy numbers $X_i$, and multimers $X_{ic}$ formed by $n_i X_i \rightleftharpoons X_{ic}$ (rates $\beta_i$, $\beta_{-i}$). Given configuration $d$, protein $i$ is produced at rate $k_{di}$ and degraded at rate $k_{-i}$ per molecule. Here $N \ge 1$, $L \ge 1$, $k_{di} \ge 0$ (zero production gives a degenerate Poisson component), $k_{-i}, \beta_i, \beta_{-i} > 0$ and $n_i \ge 1$. The slow reactions each change the promoter configuration and either bind or release one transcription-factor multimer, with nonnegative rates; their propensities carry a factor $\varepsilon > 0$. Ordering [states](state.md) by promoter configuration, the chemical master equation reads, for the distribution $p(t)$ as a row vector and generators with row rates,

$$\dot p(t) = p(t)\big(\tilde\Lambda + \varepsilon\hat\Lambda\big), \qquad \tilde\Lambda = \operatorname{diag}(\Lambda_0, \dots, \Lambda_{L-1}),$$

where $\Lambda_d$ generates the protein dynamics with the promoter frozen at $d$ (fast part) and $\hat\Lambda$ collects the promoter transitions (slow part).

**Conditional [stationary](is-stationary.md) laws.** With the promoter frozen at $d$, the proteins are independent birth–death processes and the stationary law of the non-multimerized proteins is the product Poisson distribution

$$\pi_{X\mid d}(x) = \prod_{i=1}^N \frac{\lambda_{di}^{x_i}}{x_i!}e^{-\lambda_{di}}, \qquad \lambda_{di} = \frac{k_{di}}{k_{-i}},$$

and the multimer count $X_{ic}$ is independently Poisson with mean $\dfrac{\beta_i}{n_i!\,\beta_{-i}}\Big(\dfrac{k_{di}}{k_{-i}}\Big)^{n_i}$.

**Theorem.** For $z = (d, x)$ let $w(z) = 1 + {}$(the total propensity of the fast reactions at $z$) ${}+{}$(the total unscaled propensity of the slow reactions out of $z$), and measure functions $f$ on states by the rate-weighted mass $\|f\|_w = \sum_z w(z)\,|f(z)|$. Assume, as the source does, that for some $\varepsilon_0 > 0$ and every $\varepsilon \in (0, \varepsilon_0)$ the CME has a unique stationary distribution $\bar\pi^\varepsilon$, and that it admits the expansion of the source's Eq. (8), read in this mass: there are $\bar\pi^{(0)}, \bar\pi^{(1)}$ with $\|\bar\pi^{(0)}\|_w, \|\bar\pi^{(1)}\|_w, \|\bar\pi^\varepsilon\|_w < \infty$ and $\|\bar\pi^\varepsilon - \bar\pi^{(0)} - \varepsilon\,\bar\pi^{(1)}\|_w = o(\varepsilon)$ as $\varepsilon \to 0^+$ (the existence of the expansion is a hypothesis). Then:

1. for each configuration $d$, the conditional law $\pi_{X\mid d}$, the product of the independent monomer and multimer Poisson laws above, is a stationary distribution of the fast dynamics with the promoter frozen at $d$, and the multimer count $X_{ic}$ has the conditional mean given above;
2. averaged against $\pi_{X\mid d}$, a binding reaction $TF + D^i_{d_i} \xrightarrow{\ \alpha\ } D^i_{d_i'}$ has mean propensity $\alpha\, \mathbb{E}[TF \mid D = d]$, and an unbinding reaction its constant rate; the reduced $L \times L$ matrix $\Lambda_r$, the slow generator averaged against the [conditional laws](conditional-law.md), is the generator (row rates) of the promoter chain with these averaged rates;
3. there are weights $\lambda_0, \dots, \lambda_{L-1} \ge 0$ with $\sum_d \lambda_d = 1$, stationary for $\Lambda_r$, such that $\bar\pi^{(0)}(d, x) = \lambda_d\, \pi_{X\mid d}(x)$; the joint stationary law $\bar\pi^\varepsilon$ converges in $\ell^1$ to this mixture as $\varepsilon \to 0^+$, and its monomer marginal converges pointwise to

    $$\pi(x) = \sum_{d=0}^{L-1} \lambda_d \prod_{i=1}^N \frac{\lambda_{di}^{x_i}}{x_i!}e^{-\lambda_{di}} .$$

## Sources

- M. A. Al-Radhawi, D. Del Vecchio and E. D. Sontag, "Multi-modality in gene regulatory networks with slow promoter kinetics", PLoS Computational Biology 15 (2019), e1006784, Results (Propositions 1–2, Eqs. (2)–(12), Theorem 3, Corollary 4), <https://doi.org/10.1371/journal.pcbi.1006784>, PMCID: PMC6396950.
