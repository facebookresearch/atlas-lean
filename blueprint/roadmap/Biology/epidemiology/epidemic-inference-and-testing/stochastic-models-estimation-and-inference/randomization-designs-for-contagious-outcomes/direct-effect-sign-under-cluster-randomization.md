# Direct effect sign under cluster randomization

This page concerns a randomized trial of an infectious disease intervention in clusters where infection is contagious within each cluster. It asks how the sign of the direct effect under cluster randomization relates to the treatment's effect on infectiousness when the treatment has no effect on the susceptibility of the person who receives it.

**Setting.** $N$ clusters; cluster $i$ has $n_i$ members, and infection spreads within but not between clusters. Treatment $x_{ij} \in \{0,1\}$ of member $j$ of cluster $i$ is assigned at time $0$; $T_{ij}$ is the infection time of $j$, and $Y_{ij}(t) = \mathbf{1}\{T_{ij} < t\}$ is the infection indicator, with realized value $y_{ij}(t)$. Infection follows the **structural transmission model**: a susceptible member $j$ has hazard

$$\lambda_{ij}(t) = e^{x_{ij}\beta + \eta_{ij}}\Big(\alpha + \sum_{k \ne j} y_{ik}(t)\, e^{x_{ik}\gamma + \xi_{ik}}\Big),$$

where $\alpha > 0$ is the force of infection from outside the cluster, $\eta_{ij}$ and $\xi_{ik}$ are individual susceptibility and infectiousness coefficients, $\beta$ is the treatment effect on susceptibility and $\gamma$ the treatment effect on infectiousness. The **susceptibility effect** (hazard ratio for $j$ treated versus untreated, holding the treatments and infection histories of all others fixed) is $\mathrm{SHR}_{ij} = e^{\beta}$, so $\beta = 0$ means the treatment does not protect its recipient.

Write $\mathbf{x}_i = (x_{ij}, \mathbf{x}_{i(j)})$, where $\mathbf{x}_{i(j)}$ lists the treatments of the members of cluster $i$ other than $j$, and let $\overline{Y}_{ij}(\mathcal{T}, \mathbf{x}_i)$ be the expected infection outcome $\mathbb{E}[Y_{ij}(\mathcal{T})]$ of $j$ at time $\mathcal{T}$ when the cluster's treatments are set to $\mathbf{x}_i$. For random treatments $X_{ij}$ and $\mathbf{X}_{i(j)}$, let $\overline{Y}_{ij}(\mathcal{T}, x) = \sum_{\mathbf{x}_{i(j)} \in \{0,1\}^{n_i-1}} \overline{Y}_{ij}(\mathcal{T}, x, \mathbf{x}_{i(j)}) \Pr(\mathbf{X}_{i(j)} = \mathbf{x}_{i(j)} \mid X_{ij} = x)$; it averages the expected infection outcome over the conditional law of the other cluster members' treatments given $X_{ij} = x$. The **individual average direct effect** at a fixed follow-up time $\mathcal{T}$ is $DE_{ij}(\mathcal{T}) = \overline{Y}_{ij}(\mathcal{T}, 1) - \overline{Y}_{ij}(\mathcal{T}, 0)$. The **cluster-average** and **population-average direct effects** are $DE_i(\mathcal{T}) = n_i^{-1} \sum_{j=1}^{n_i} DE_{ij}(\mathcal{T})$ and $DE(\mathcal{T}) = N^{-1} \sum_{i=1}^{N} DE_i(\mathcal{T})$.

Under **cluster randomization**, for a fixed $0 < p < 1$, all members of a cluster are treated with probability $p$, otherwise none. Here $\operatorname{sign} z$ is $1$, $0$ or $-1$ when $z$ is positive, zero or negative.

**Theorem.** Suppose $\beta = 0$ (no susceptibility effect), $\mathcal{T} > 0$ (with $\alpha = 0$ or $\mathcal{T} = 0$ nobody is infected and $DE_{ij} = 0$ for every $\gamma$), and every cluster has $n_i \ge 2$ members. Under cluster randomization, $\operatorname{sign} DE_{ij}(\mathcal{T}) = \operatorname{sign}\gamma$. The same signs hold for the cluster-average and population-average direct effects $DE_i(\mathcal{T})$ and $DE(\mathcal{T})$.

The hypothesis $n_i \ge 2$ is needed. In a singleton cluster ($n_i = 1$), $j$ has no cluster-mates, so its hazard $e^{\eta_{ij}}\alpha$ is the same in both arms and $DE_{ij}(\mathcal{T}) = 0$ for every $\gamma \neq 0$. The coupling below needs a cluster-mate whose treatment differs between the arms.

## Expansion

When $\beta = 0$, $j$'s own treatment enters its hazard only through the treatments of the others. Under cluster randomization, a treated subject's cluster-mates are all treated, and an untreated subject's cluster-mates are all untreated. The sign claims follow from a coupling. Lemma: $Y^1$ stochastically dominates $Y^0$ iff there is a coupling with $\tilde Y^1 \ge \tilde Y^0$ almost surely. An explicit algorithm runs the two epidemics on shared exponential clocks; when $\gamma < 0$ every infection hazard in one arm dominates the other at all times, so the infection indicator of $j$ is ordered pathwise, and taking expectations gives the strict sign.

## Sources

- Daniel J. Eck, Olga Morozova, Forrest W. Crawford, "Randomization for the susceptibility effect of an infectious disease intervention", Journal of Mathematical Biology 85 (2022), 37, <https://doi.org/10.1007/s00285-022-01801-8>. Published version of arXiv:1808.05593, cited next; locators there refer to the arXiv version.
- Daniel J. Eck, Olga Morozova, Forrest W. Crawford, "Randomization for the susceptibility effect of an infectious disease intervention", arXiv (2018). Proposition 3, Corollary 3. <https://doi.org/10.48550/arXiv.1808.05593>
