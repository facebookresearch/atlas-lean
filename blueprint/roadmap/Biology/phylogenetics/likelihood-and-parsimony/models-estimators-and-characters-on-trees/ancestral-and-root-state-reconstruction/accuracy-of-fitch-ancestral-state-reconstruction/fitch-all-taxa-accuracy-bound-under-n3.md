# Fitch all-taxa accuracy bound under N3

How accurately does the Fitch algorithm, applied to all taxa of a rooted binary ultrametric tree, recover the root state of a three-state character under the symmetric model $N_3$, compared with reading the root state off a single taxon?

**Setting.** $T$ is a rooted binary phylogenetic tree with root $\rho$ and leaf set $X$, *ultrametric* (equal expected number of substitutions from the root to every leaf). A character $f: X \to \mathcal{A}$, assigning a state to each leaf, evolves under the symmetric $3$-state model $N_3$ on alphabet $\mathcal{A}$, $|\mathcal{A}| = 3$: the root state is uniform on $\mathcal{A}$, and on each edge the probability $p_e$ of changing to any one specific other state is the same for all pairs of states, with $0\le p_e\le 1/3$ on every edge $e$. Let $p$ be the probability that a given leaf is in one specific state different from the root state, so a single leaf shows the root state with probability $1 - 2p$. The Fitch algorithm on the leaf data $f$ returns a set $\mathrm{MP}(f, T) \subseteq \mathcal{A}$ of most parsimonious root states; choosing uniformly from it gives the *reconstruction accuracy*

$$
RA(X) = \sum_{\alpha \in \mathcal{R} \subseteq \mathcal{A}} \frac{1}{|\mathcal{R}|}\, \mathbb{P}\big(\mathrm{MP}(f, T) = \mathcal{R} \mid \rho = \alpha\big),
$$

where $\alpha$ is the root state and the sum runs over the sets $\mathcal{R} \subseteq \mathcal{A}$ that contain $\alpha$.

**Theorem.** For every rooted binary ultrametric tree: *(Three states, $N_3$.)* $RA(X) \ge 1 - 2p$, so Fitch with all taxa is at least as accurate as reconstructing the root from any single taxon.

## Depends on

- [Fitch's algorithm](../../../small-parsimony-problem/fitch.md)

## Proof depends on

- [Fitch's algorithm](../../../small-parsimony-problem/fitch.md)

## Expansion

This settles, for $r = 3$, the conjecture of Li, Steel and Zhang that on ultrametric trees under a symmetric model, using all terminal taxa is never worse than using one of them; the case $r = 2$ was known earlier. The question matters because earlier studies found that, counterintuitively, adding taxa can decrease reconstruction accuracy.

## Sources

- L. Herbst, M. Fischer, "On the accuracy of ancestral sequence reconstruction for ultrametric trees with parsimony", arXiv:1706.06085 (2017): Section 4, Theorem 2. <https://doi.org/10.48550/arXiv.1706.06085> Published version: Bulletin of Mathematical Biology 80 (2018) 864–879, <https://doi.org/10.1007/s11538-018-0407-5>.
