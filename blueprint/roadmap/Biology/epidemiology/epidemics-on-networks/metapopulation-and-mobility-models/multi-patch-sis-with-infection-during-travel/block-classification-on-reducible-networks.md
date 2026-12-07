# Block classification on reducible networks

This page concerns a multi-region SIS model with infection during travel when the transportation network is not strongly connected. It asks which groups of strongly connected regions keep the disease and which groups lose it.

Consider $n \ge 2$ regions $\Omega = \{1,\dots,n\}$. In region $j$ let $N_j$ be the total population and $I_j$ the infectives, with recruitment $A_j > 0$, death rate $d_j > 0$, recovery $\delta_j \ge 0$ and contact rate $\beta_j > 0$ (standard incidence). Individuals (susceptible and infective alike) leave region $k$ for region $j$ at per-capita rate $\alpha_{jk} \ge 0$, travel for time $\tau_{jk} \ge 0$ without births or deaths, and during the journey follow SIS dynamics with contact rate $\beta^T_{jk}$ and recovery $\delta^T_{jk}$ (with $\beta^T_{jk} \ne \delta^T_{jk}$). With $l_j = \sum_k \alpha_{kj}$, solving the travel stage along characteristics gives the delay system

$$\dot N_j = A_j - (d_j + l_j) N_j + \sum_{k} \alpha_{jk} N_k(t - \tau_{jk}),$$

$$\dot I_j = I_j\Bigl(\beta_j - d_j - \delta_j - l_j - \beta_j \frac{I_j}{N_j}\Bigr) + \sum_k \frac{\alpha_{jk} e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} I_k(t - \tau_{jk})}{1 + \frac{e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} - 1}{\beta^T_{jk} - \delta^T_{jk}}\, \beta^T_{jk}\, \frac{I_k(t - \tau_{jk})}{N_k(t - \tau_{jk})}}.$$

The next-generation matrix is

$$M = \operatorname{diag}\Bigl(\frac{\beta_j}{d_j + \delta_j + l_j}\Bigr) + \Bigl(\frac{\alpha_{jk}\, e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}}}{d_k + \delta_k + l_k}\Bigr)_{j,k}.$$

Order regions so that $(\alpha_{jk})$ is block lower triangular with irreducible (or $1 \times 1$) diagonal blocks $1,\dots,m$, and let $\mathcal R_p$ be the spectral radius of the $p$-th diagonal block of $M$. Block $h$ has a transport connection into block $p$ when $\alpha_{jk} > 0$ for some region $j$ in block $p$ and some region $k$ in block $h$. Consider initial data with infectives present in every block (the initial infective history is not identically zero on any block). Block $p$ is **endemic** (respectively **disease free**) if $(I_j(t))_{j \in \text{block } p}$ converges to a fixed strictly positive vector (respectively to $0$) for every such solution.

**Proposition.** For such initial data, block $1$ is endemic iff $\mathcal R_1 > 1$. For $p \ge 2$: if some endemic block $h < p$ has a transport connection into block $p$, then block $p$ is endemic; otherwise block $p$ is disease free iff $\mathcal R_p \le 1$.

## Expansion

For a reducible network, block $1$ receives no inflow, so the threshold result for a strongly connected network ([R0 threshold on strongly connected networks](r0-threshold-on-strongly-connected-networks.md)) applies to it. Assume that blocks $1,\dots,p-1$ have converged. Then the inflow into block $p$ converges either to zero or to a positive forcing. Positive forcing makes the zero state of block $p$ impossible as a limit, and the forced cooperative sublinear system has a unique positive attractor. Zero forcing reduces block $p$ to its own threshold $\mathcal R_p$. For example, a region with local reproduction number below one stays endemic if it receives immigrants from an endemic region.

## Sources

- Y. Nakata, G. Röst, "Global analysis for spread of infectious diseases via transportation networks", *Journal of Mathematical Biology* (2015), Proposition 5.10, <https://doi.org/10.1007/s00285-014-0801-z> (PMC7080142).
