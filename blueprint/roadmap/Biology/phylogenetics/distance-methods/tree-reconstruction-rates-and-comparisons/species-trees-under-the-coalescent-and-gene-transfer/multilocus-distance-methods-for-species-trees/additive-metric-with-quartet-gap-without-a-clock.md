# Additive metric with quartet gap without a clock

Without a molecular clock, mutation rates differ across the branches of the species tree. This page asks whether the Jukes–Cantor corrected expected mismatch fractions of the concatenated genes still match the species tree $S$ on quartets of species, and how far apart they are.

**Model.** A rooted binary species tree $S$ on $n$ leaves (species) $L$ has branch lengths $\tau_e > 0$ in coalescent units and per-branch mutation rates $\mu_e > 0$. Let $f = \min_e\tau_e$ (shortest branch) and $\mu_L = \min_e\mu_e$. Each of $m$ independent genes has a gene tree drawn from the multispecies coalescent on $S$ (one lineage per species). A gene-tree edge $\tilde e$ overlapping species edges $e$ for lengths $\sigma_{e\cap\tilde e}$ gets effective length $\delta_{\tilde e} = \sum_e\mu_e\sigma_{e\cap\tilde e}$, and $k$ sites per gene evolve independently along the gene tree under the Jukes–Cantor model, so two leaves at effective distance $\delta$ differ at a site with probability $\tfrac34(1 - e^{-4\delta/3})$. Write $\chi^{ij}_X$ for the state of species $X$ at site $j$ of gene $i$ and, for every pair of leaves $X, Y$,

$$\hat p_{XY} = \frac{1}{mk}\sum_{i\le m,\ j\le k}\mathbf 1\{\chi^{ij}_X \ne \chi^{ij}_Y\}, \qquad d_{XY} = -\tfrac34\log\big(1 - \tfrac43\mathbb E[\hat p_{XY}]\big),$$

where $\mathbb E$ denotes expectation over the gene trees and the sites. So $d_{AB}$, $d_{AC}$, $d_{AD}$, $d_{BC}$, $d_{BD}$ and $d_{CD}$ are this formula for the named pairs. For four leaves, $((A,B),(C,D))$ or $(((A,B),C),D)$ holds in $S$ when $S$ restricted to $A, B, C, D$ has that rooted shape. A dissimilarity on $L$ is an additive metric for $S$ when it is the sum of edge weights along the paths of $S$. Let

$$\alpha_{\mathrm{add}} = \tfrac34\log\big(\tfrac83\mu_L(1 - e^{-f}) + 1\big),$$

which is positive because $\mu_L > 0$.

**Theorem.** In general, without a molecular clock, $\{d_{XY}\}_{X,Y\in L}$ is an additive metric for $S$ with a quartet gap: if $((A,B),(C,D))$ or $(((A,B),C),D)$ holds in $S$, then

$$d_{AC} + d_{BD} = d_{AD} + d_{BC} > d_{AB} + d_{CD} + \alpha_{\mathrm{add}}.$$

## Depends on

- [The multispecies coalescent](../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Closed form of the Jukes–Cantor difference probability](../../../../substitution-models/jukes-cantor-model/p-diff-eq.md)
- [Jukes–Cantor distance](../../../../substitution-models/jukes-cantor-model/jc-distance.md)

## Proof depends on

None.

## Expansion

In the non-clock case the Jukes–Cantor correction is concave, so $d$ is not the expected gene-tree distance but still satisfies the four-point condition with a gap proportional to the minimal mutation rate times $1 - e^{-f}$.

## Sources

- Gautam Dasarathy, Robert Nowak, Sebastien Roch, "Data requirement for phylogenetic inference from multiple loci: a new distance method", arXiv (2014). Theorem 3. <https://doi.org/10.48550/arXiv.1404.7055>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 12(2) (2015), 422–432, <https://doi.org/10.1109/tcbb.2014.2361685>; the locator refers to the arXiv version.
