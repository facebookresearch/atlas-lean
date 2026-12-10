# Global attractor on any transport network

This page concerns the long-term behaviour of a multi-region SIS model with infection during travel, for any transportation network, strongly connected or not. It asks whether the system always settles to one equilibrium.

Consider $n \ge 2$ regions $\Omega = \{1,\dots,n\}$. In region $j$ let $N_j$ be the total population and $I_j$ the infectives, with recruitment $A_j > 0$, death rate $d_j > 0$, recovery $\delta_j \ge 0$ and contact rate $\beta_j > 0$ (standard incidence). Individuals (susceptible and infective alike) leave region $k$ for region $j$ at per-capita rate $\alpha_{jk} \ge 0$, travel for time $\tau_{jk} \ge 0$ without births or deaths, and during the journey follow SIS dynamics with contact rate $\beta^T_{jk}$ and recovery $\delta^T_{jk}$ (with $\beta^T_{jk} \ne \delta^T_{jk}$). With $l_j = \sum_k \alpha_{kj}$, solving the travel stage along characteristics gives the delay system (the system)

$$\dot N_j = A_j - (d_j + l_j) N_j + \sum_{k} \alpha_{jk} N_k(t - \tau_{jk}),$$

$$\dot I_j = I_j\Bigl(\beta_j - d_j - \delta_j - l_j - \beta_j \frac{I_j}{N_j}\Bigr) + \sum_k \frac{\alpha_{jk} e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} I_k(t - \tau_{jk})}{1 + \frac{e^{(\beta^T_{jk} - \delta^T_{jk})\tau_{jk}} - 1}{\beta^T_{jk} - \delta^T_{jk}}\, \beta^T_{jk}\, \frac{I_k(t - \tau_{jk})}{N_k(t - \tau_{jk})}}.$$

Order regions so that $(\alpha_{jk})$ is block lower triangular with irreducible (or $1 \times 1$) diagonal blocks $1,\dots,m$. Initial data have infectives present in every block when the initial infective history is not identically zero on any block.

**Theorem.** The system always has an equilibrium that is globally asymptotically stable for initial data with infectives present in every block.

## Expansion

Induction over blocks gives the result. Which blocks of this equilibrium are endemic and which are disease free is given by the separate block classification of [Block classification on reducible networks](block-classification-on-reducible-networks.md). An endemic block seeds every block downstream of it, so partially endemic equilibria coexist with disease-free blocks upstream.

## Sources

- Y. Nakata, G. Röst, "Global analysis for spread of infectious diseases via transportation networks", *Journal of Mathematical Biology* (2015), Theorem 5.11, <https://doi.org/10.1007/s00285-014-0801-z> (PMC7080142).
