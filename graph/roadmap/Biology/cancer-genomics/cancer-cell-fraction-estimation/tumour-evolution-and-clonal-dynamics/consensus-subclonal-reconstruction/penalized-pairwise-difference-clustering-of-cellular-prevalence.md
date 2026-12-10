# Penalized pairwise-difference clustering of cellular prevalence

For $N \ge 1$ single-nucleotide variants $i = 1, \dots, N$ with variant read count $r_i$ out of $n_i$ reads, tumour purity $\rho \in (0,1]$ and clonal total copy number $C_i$, estimate the multiplicity

$$m_i = \Big[\frac{r_i}{n_i}\, \frac{\rho C_i + 2(1 - \rho)}{\rho}\Big]_0, \qquad [x]_0 = \max\{1, \operatorname{round}(x)\},$$

and model $r_i \sim \mathrm{Binomial}(n_i, \theta_i)$ with expected variant allele fraction

$$\theta_i = \frac{\phi_i\, m_i}{2(1 - \rho) + \rho C_i}, \qquad \phi_i = \frac{e^{\omega_i}}{1 + e^{\omega_i}},$$

where $\phi_i \in (0,1)$ is the cellular prevalence. Fix a finite nonempty set $\Lambda$ of tuning parameters $\lambda \ge 0$ and, for each $\lambda \in \Lambda$, a penalty $p_\lambda : \mathbb{R} \to \mathbb{R}$ with $p_\lambda(0) = 0$ and $p_\lambda(t) \ge 0$ for $t \ge 0$. For $\lambda \in \Lambda$, a fit is any $\hat\omega$ with $0 < \theta_i < 1$ for every $i$ that minimizes, over all $\omega$ with $0 < \theta_i < 1$ for every $i$,

$$\frac12 \sum_{i=1}^{N} \frac{n_i (\theta_i - \hat\theta_i)^2}{\theta_i (1 - \theta_i)} + \sum_{1 \le i < j \le N} p_\lambda\big(\lvert \omega_i - \omega_j \rvert\big),$$

with $\hat\theta_i = r_i / n_i$, and a supplied selection rule decides which pairs $(\lambda, \hat\omega)$ of a tuning parameter in $\Lambda$ and a fit for it are kept. Variants with equal fitted $\hat\omega_i$ form the initial clusters. An initial cluster holding at least $1\%$ of the variants keeps its prevalence; every smaller one moves as a whole, all at once, to an initial cluster holding at least $1\%$ of the variants whose fitted prevalence $\hat\phi_j$ is nearest its own in absolute difference (any nearest one when several tie). The CliP estimates are the triples $(\lambda, \hat\omega, P)$ so obtained, $P$ being the resulting partition of the variants; no fit and no cluster holding at least $1\%$ of the variants need exist.

## Sources

- S. C. Dentro, I. Leshchiner, K. Haase et al., "Characterizing genetic intra-tumor heterogeneity across 2,658 human cancer genomes", Cell 184 (2021), <https://doi.org/10.1016/j.cell.2021.03.009> (PMC8054914). STAR Methods, subclonal architecture methods and consensus approaches.
