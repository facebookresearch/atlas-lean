# METAL data requirement without a clock

Without a molecular clock, METAL estimates the species tree, up to its root, by running a distance method on Jukes–Cantor corrected mismatch fractions of the concatenated genes. This page asks how many genes, and how many sites per gene, METAL needs to recover the tree with high probability.

**Model.** A rooted binary species tree $S$ on $n$ leaves (species) $L$ has branch lengths $\tau_e > 0$ in coalescent units and per-branch mutation rates $\mu_e > 0$. For leaves $X, Y$, $\tau_{XY}$ is the length of the path joining them in $S$. Let $f = \min_e\tau_e$ (shortest branch), $\Delta = \max_{A,B\in L}\tau_{AB}$ (diameter), $\mu_L = \min_e\mu_e$ (smallest mutation rate) and $\mu_U = \max_e\mu_e$ (largest mutation rate). No molecular clock is assumed: the rates $\mu_e$ and the population sizes may differ across branches. Each of $m$ independent genes has a gene tree drawn from the multispecies coalescent on $S$ (one lineage per species). A gene-tree edge $\tilde e$ overlapping species edges $e$ for lengths $\sigma_{e\cap\tilde e}$ gets effective length $\delta_{\tilde e} = \sum_e\mu_e\sigma_{e\cap\tilde e}$, and $k$ sites per gene evolve independently along the gene tree under the Jukes–Cantor model, so two leaves at effective distance $\delta$ differ at a site with probability $\tfrac34(1 - e^{-4\delta/3})$. Write $\chi^{ij}_X$ for the state of species $X$ at site $j$ of gene $i$ and, for every pair of leaves $X, Y$,

$$\hat p_{XY} = \frac{1}{mk}\sum_{i\le m,\ j\le k}\mathbf 1\{\chi^{ij}_X \ne \chi^{ij}_Y\}, \qquad \hat d_{XY} = -\tfrac34\log\big(1 - \tfrac43\hat p_{XY}\big),$$

so $\hat p_{XY}$ is the fraction of sites where $X$ and $Y$ differ in the concatenated genes and $\hat d_{XY}$ is its Jukes–Cantor correction; $\log$ is the natural logarithm. METAL is the procedure that runs a distance method which returns an additive tree (for example neighbor joining) on $L$ with $\{\hat d_{XY}\}_{X,Y\in L}$ as the dissimilarity. The unrooted $S$ is the tree $S$ with its root removed, that is, its unrooted topology on $L$. Let

$$\alpha_{\mathrm{add}} = \tfrac34\log\big(\tfrac83\mu_L(1 - e^{-f}) + 1\big),$$

which is positive because $\mu_L > 0$ and $f > 0$. Let $\epsilon > 0$, and let $\binom n4$ be the number of quartets of leaves. Probabilities are over the gene trees and the sites.

**Theorem.** METAL, a quartet-based distance method (e.g. neighbor joining) run on $\hat d$, recovers the unrooted $S$ with probability at least $1-\epsilon$ whenever $k\ge1$ and

$$m \ge \frac{e^{\frac{8\mu_U\Delta}{3}}(8\mu_U+3)^2(24+8\alpha_{\mathrm{add}})^2}{162\,\alpha_{\mathrm{add}}^2}\log\Big(\frac{16\binom n4}{\epsilon}\Big).$$

## Depends on

- [The multispecies coalescent](../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Closed form of the Jukes–Cantor difference probability](../../../../substitution-models/jukes-cantor-model/p-diff-eq.md)
- [Jukes–Cantor distance](../../../../substitution-models/jukes-cantor-model/jc-distance.md)
- [Additive metric with quartet gap without a clock](additive-metric-with-quartet-gap-without-a-clock.md)

## Proof depends on

- [Additive metric with quartet gap without a clock](additive-metric-with-quartet-gap-without-a-clock.md)

## Expansion

Hoeffding's inequality applied to the $mk$ indicator variables, with a union bound over the $\binom n4$ quartets, turns the gap into the sample bound. As $f\to0$, $\alpha_{\mathrm{add}}$ behaves like a constant times $f$, so the bound behaves like a constant times $f^{-2}$. So a total of $mk = O(f^{-2})$ sites, even one site per gene, suffices.

## Sources

- Gautam Dasarathy, Robert Nowak, Sebastien Roch, "Data requirement for phylogenetic inference from multiple loci: a new distance method", arXiv (2014). Theorem 4. <https://doi.org/10.48550/arXiv.1404.7055>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 12(2) (2015), 422–432, <https://doi.org/10.1109/tcbb.2014.2361685>; the locator refers to the arXiv version.
