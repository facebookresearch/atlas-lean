# OptiNet scale selection for nearest-neighbor classification

**Definition (Hanneke–Kontorovich–Sabato–Weiss, Algorithm 1).** Let $S_n=((x_i,y_i))_{i=1}^n$ be a nonempty sample with $x_i\in\mathcal X$ and $y_i\in\{0,1\}$, where $(\mathcal X,\rho)$ is a metric space. Fix a confidence parameter $\delta\in(0,1)$ and use the explicit function $Q(n,\alpha,m,\delta)$ from the [two-index compression bound](agnostic-two-index-compression-bound.md), where $\alpha$ is the empirical error and $m$ is the compression size. This is (3.2) for $n\ge 2$, with the stated continuous interpretation at $n=2$; for $n=1$, use the linked page's editorial convention $Q(1,\alpha,2,\delta)=1$. OptiNet considers the positive distances $\rho(x_i,x_j)$ between sample points, together with the scale $\infty$.

For each finite candidate $\gamma$, choose a maximal subset $N_\gamma$ of the sample points whose distinct members are at distance at least $\gamma$ from each other. At $\gamma=\infty$, choose $N_\infty$ to be a singleton from $\{x_1,\ldots,x_n\}$. Assign each point of $\mathcal X$ to its nearest center in $N_\gamma$, breaking distance ties by taking the least center in a fixed measurable total order on $\mathcal X$. Label each center with the most frequent label among the sample observations assigned to it, breaking label ties by a fixed preference order on $\{0,1\}$. Let $h_\gamma$ be the 1-nearest-neighbor classifier on these relabeled centers, let $\alpha_n(\gamma)$ be its fraction of misclassified sample observations, and put $M_n(\gamma)=2|N_\gamma|$. Return $h_{\gamma_*}$, where $\gamma_*$ minimizes $Q(n,\alpha_n(\gamma),M_n(\gamma),\delta)$ over the candidate scales.

## Depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [Agnostic generalization bound for two-index nearest-neighbor compression](agnostic-two-index-compression-bound.md)

## Sources

- S. Hanneke, A. Kontorovich, S. Sabato and R. Weiss, *Universal Bayes consistency in metric spaces*, Annals of Statistics 49(4) (2021), §2, p. 2132 (nets and Voronoi cells), and §3, pp. 2133–2135 ((3.1), Algorithm 1, and (3.2)). <https://doi.org/10.1214/20-AOS2029>
