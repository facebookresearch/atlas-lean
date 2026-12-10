# Asymptotic distinguishability of two large trees

This page is about an equal-weight mixture of two phylogenetic trees on the same large leaf set, under a common, known GTR rate matrix. It asks how far apart, in total variation, the single-site leaf distributions of the two trees are for a typical such mixture.

**Setting.** Fix $\Theta \ge 2$, $0 < f \le g < \infty$ and a lower bound $\underline\nu > 0$. A $\Theta$-**mixture model** $(\mathbb T,\nu,Q)$ on leaf set $[n]$ consists of $\Theta$ weighted binary phylogenetic trees $T_1,\dots,T_\Theta$ on the same $n$ leaves, with all branch lengths in $[f,g]$, mixing weights $\nu_\theta \ge \underline\nu > 0$, and a common general time-reversible (GTR) rate matrix $Q$. $Q$ has a stationary distribution $\pi$ with all entries positive. The rate matrix $Q$ is fixed and known throughout. Let $\Theta\text{-M}(f,g,\underline\nu,n)$ be the set of such models. It has its Borel $\sigma$-algebra. On this page, $\Theta = 2$ and $\underline\nu = 1/2$, so every model has $\nu = (1/2,1/2)$.

For one tree $T$ with branch lengths $w_e$, let $\mathcal D_l[T,Q]$ be the distribution of the states at the leaves of one character that evolves along $T$ under $Q$. The root state is drawn from $\pi$, and along each edge $e$ the state changes by the transition matrix $\exp(w_e Q)$. For two probability measures $\mathcal D$, $\mathcal D'$ on the same space, the total variation distance is $\|\mathcal D - \mathcal D'\|_{\mathrm{TV}} = \sup_B |\mathcal D(B) - \mathcal D'(B)|$, where the supremum is over all events $B$.

A probability measure $\lambda$ on $\Theta\text{-M}(f,g,\underline\nu,n)$ is **permutation-invariant** if it is invariant under relabelling the leaves of each tree separately. That is, take any Borel set $A$ and any permutations $\Pi_1,\dots,\Pi_\Theta$ of $[n]$. Let $A_\Pi$ be the set of models that are in $A$ after the leaves of each $T_\theta$ are relabelled by $\Pi_\theta$. Then $\lambda[A] = \lambda[A_\Pi]$.

For each $n \ge 1$, $\lambda_n$ denotes a permutation-invariant probability measure on $\Theta\text{-M}(f,g,\underline\nu,n)$. Also, $A_n$ denotes a Borel subset of $\Theta\text{-M}(f,g,\underline\nu,n)$, which is a measurable set of mixture models on $n$ leaves. The set $\bigcup_n A_n$ contains the models that lie in some $A_n$. Finally, $o_n(1)$ denotes a quantity that tends to $0$ as $n \to \infty$ while $\Theta$, $f$, $g$ and $\underline\nu$ stay fixed.

**Theorem.** There are Borel sets $A_n \subseteq \Theta\text{-M}(f,g,\underline\nu,n)$ such that, for every sequence of permutation-invariant probability measures $\lambda_n$, $\lambda_n[A_n] = 1 - o_n(1)$ as $n \to \infty$. For $\Theta = 2$ and $\nu = (1/2,1/2)$, every model in $\bigcup_n A_n$ satisfies
$$\bigl\|\mathcal D_l[T_1,Q] - \mathcal D_l[T_2,Q]\bigr\|_{\mathrm{TV}} = 1 - o_n(1).$$

## Expansion

The key statistic is the empirical correlation between pairs of leaves at bounded evolutionary distance. Under one tree, the number of pairs of leaves that are close in that tree concentrates sharply (Azuma/McDiarmid-type concentration over sites and leaf pairs). Under a "generic" second tree, obtained by an independent relabelling, almost no pair close in $T_1$ is close in $T_2$. A single site therefore reveals, with high probability, which component generated it, through a test based on correlations of nearby leaves.

## Sources

- Elchanan Mossel, Sébastien Roch, "Phylogenetic mixtures: Concentration of measure in the large-tree limit", arXiv (2011). Section 2, Theorem 2 (Tree distance). <https://doi.org/10.48550/arXiv.1108.3112>. Published version: The Annals of Applied Probability 22(6) (2012), 2429–2459, <https://doi.org/10.1214/11-aap837>; the locator above refers to the arXiv version.
