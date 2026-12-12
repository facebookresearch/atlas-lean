# Airy limit law of the Sackin indices of random galled trees

**Setting.** A (rooted, binary) *phylogenetic network* is a directed acyclic graph without multiple edges whose nodes are a unique root (indegree $0$, outdegree $2$), leaves (indegree $1$, outdegree $0$), tree nodes (indegree $1$, outdegree $2$) and reticulation nodes (indegree $2$, outdegree $1$); it is labeled if its leaves carry distinct labels and unlabeled otherwise. A *tree-cycle* (gall) is a pair of edge-disjoint paths from the root or a tree node to a reticulation node whose intermediate nodes are tree nodes. Galls may start at the root, following the source's symbolic specification of galled trees, which includes galled trees with the root inside a gall; the source's Definition 2, read literally, has a tree-cycle start at a tree node and so would exclude the root. A *galled tree* is a phylogenetic network in which every reticulation node lies in a tree-cycle and any two tree-cycles are node-disjoint. A galled tree is *simplex* if every reticulation node is followed by a leaf, and *normal* if the two parents of each reticulation node are not in an ancestor–descendant relationship. For a leaf $x$ of a galled tree $N$, let $h^+(x)$ and $h^-(x)$ be the lengths of a longest and a shortest path from the root to $x$. The two Sackin indices are

$$S^+(N) = \sum_{x \in L} h^+(x), \qquad S^-(N) = \sum_{x \in L} h^-(x),$$

summing over the leaf set $L$. Let $S_n^{(*,**)}$ be the Sackin index of a galled tree with $n$ leaves drawn uniformly from its class, labeled ($* = \ell$) or unlabeled ($* = u$), using longest ($** = \max$) or shortest ($** = \min$) paths.

**Theorem.** In every one of these cases, as $n \to \infty$,

$$\mathbb{E}\,S_n^{(*,**)} \sim \sqrt{\pi}\,\mu^{(*,**)}\,n^{3/2},$$

and, weakly and with convergence of all moments,

$$\frac{S_n^{(*,**)}}{\mu^{(*,**)}\,n^{3/2}} \xrightarrow{d} S,$$

where $S$ is the Airy distribution, determined by $\mathbb{E}S^m = \frac{2\sqrt{\pi}}{\Gamma((3m-1)/2)}\Omega_m$ for $m \ge 1$, with $\Omega_1 = \frac12$ and $\Omega_m = \frac{m(3m-4)}{2}\,\Omega_{m-1} + \frac12\sum_{\ell=1}^{m-1}\binom{m}{\ell}\Omega_\ell\,\Omega_{m-\ell}$ for $m \ge 2$ (so $\mathbb{E}S = \sqrt\pi$). The constants are:

| class | $\mu^{(\ell,\max)}$ | $\mu^{(\ell,\min)}$ | $\mu^{(u,\max)}$ | $\mu^{(u,\min)}$ |
|---|---|---|---|---|
| galled trees | $\frac{47}{32} + \frac{39\sqrt{17}}{544} \approx 1.76434$ | $\frac{49}{32} - \frac{7\sqrt{17}}{544} \approx 1.47820$ | $\approx 1.70991$ | $\approx 1.43507$ |
| simplex galled trees | $\sqrt{(2+\sqrt2)/2} \approx 1.30656$ | $\sqrt{(2+\sqrt2)/2} \approx 1.30656$ | $\approx 1.25148$ | $\approx 1.25148$ |
| normal galled trees | $\approx 0.64342$ | $\approx 0.60628$ | $\approx 1.12554$ | $\approx 1.06326$ |

For normal galled trees, $\mu^{(\ell,\max)}$ is given exactly by

$$\mu^{(\ell,\max)} = \frac{\rho\,C'\,\Sigma}{C}, \qquad C = \sqrt{\frac{\rho}{2\bigl(1 + 3\tau/(1-\tau)^4\bigr)}}, \qquad C' = \sqrt{\frac{1}{2\rho\bigl(1 + 3\tau/(1-\tau)^4\bigr)}},$$

$$\Sigma = \frac{\tau\,(2\tau^5 - 4\tau^4 - 2\tau^3 + 5\tau^2 + \tau + 2)}{2(1+\tau)^3(1-\tau)^4\left(\dfrac{6C}{1-\tau} - \dfrac{\tau\,(6C\tau^2 - 10C\tau + 3C)}{(1-\tau)^3} + \dfrac{2C}{\tau}\right)},$$

for $\rho, \tau \in (0, 1)$ with $\tau = \rho + \frac{\tau^2}{2} + \frac{\tau}{2}\left(\frac{\tau}{1-\tau}\right)^2$ and $1 = \tau + \frac12\left(\frac{\tau}{1-\tau}\right)^2 + \frac{\tau^2}{(1-\tau)^3}$. For simplex galled trees, the two unlabeled constants are equal: $\mu^{(u,\max)} = \mu^{(u,\min)}$.

## Sources

- Michael Fuchs and Bernhard Gittenberger, "Sackin indices for labeled and unlabeled classes of galled trees", *Journal of Mathematical Biology* 90 (2025), 42, <https://doi.org/10.1007/s00285-025-02205-0>. Preprint version: arXiv:2407.13892 (2024), Definitions 1–5 (networks, galled trees, simplex and normal galled trees, $h^\pm$ and $S^\pm$), Theorems 1 and 2 with Tables 1 and 2 and the remark after them that the simplex mean constants of the two Sackin indices coincide (Section 1), the symbolic specification of galled trees (Section 2), the dominant singularity of normal galled trees (Section 5.2), <https://doi.org/10.48550/arXiv.2407.13892>.
