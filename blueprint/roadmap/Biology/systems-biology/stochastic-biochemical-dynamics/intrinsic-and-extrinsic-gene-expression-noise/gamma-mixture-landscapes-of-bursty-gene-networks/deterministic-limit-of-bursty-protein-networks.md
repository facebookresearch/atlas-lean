# Deterministic limit of bursty protein networks

This page asks what the bursty protein network model looks like when bursts are much more frequent than protein degradation. It relates the random protein trajectories on finite time intervals to a system of ordinary differential equations.

**Setting.** The protein levels $P = (P_1, \dots, P_n) \in \mathbb{R}_+^n$ of $n$ genes evolve as follows. Between bursts each $P_i$ decays as $P_i' = -d_{1,i} P_i$, with degradation rate $d_{1,i}$. At rate $k^\theta_{\mathrm{on},i}(P)$, $P_i$ jumps by an independent exponential burst size with rate $c_i$ (mean $1/c_i$). The burst-rate functions are

$$k^\theta_{\mathrm{on},i}(P) = k_{0,i} + (k_{1,i} - k_{0,i})\,\sigma_i^\theta(P), \qquad \sigma^\theta_i(P) = \Big(1 + \exp\big(-\beta_i - \textstyle\sum_{j} \theta_{ij} P_j\big)\Big)^{-1},$$

with $0 < k_{0,i} < k_{1,i}$, basal activity $\beta_i$ and network matrix $\theta = (\theta_{ij})$.

**Theorem.** Let $\varepsilon$ be the ratio of the typical protein degradation rate to the typical burst rate. As $\varepsilon \to 0$, trajectories on finite time intervals converge in probability to solutions of

$$P_i' = \frac{k^\theta_{\mathrm{on},i}(P)}{c_i} - d_{1,i} P_i, \qquad i = 1, \dots, n.$$

**Context.** The stable equilibria (attractors) $P_z$ of this system solve $P_i = k^\theta_{\mathrm{on},i}(P)/(c_i d_{1,i})$. Their basins $Z = \{z_1, \dots, z_m\}$ are identified with cell types. For small $\varepsilon$, transitions between basins are rare events on time scales of order $e^{C/\varepsilon}$, where $C$ is a constant that depends on the basins. The source gives this as a heuristic, not as a proved result.

## Expansion

Replacing the jump term by its mean $k_{\mathrm{on},i}(P)/c_i$ gives the deterministic limit.

## Sources

- E. Ventre, "Reverse engineering of a mechanistic model of gene expression using metastability and temporal dynamics", *In Silico Biology* 14(3–4) (2021) 89–113. Section 2.3, Eq. (4). <https://doi.org/10.3233/isb-210226>. PMCID: PMC8842760.
