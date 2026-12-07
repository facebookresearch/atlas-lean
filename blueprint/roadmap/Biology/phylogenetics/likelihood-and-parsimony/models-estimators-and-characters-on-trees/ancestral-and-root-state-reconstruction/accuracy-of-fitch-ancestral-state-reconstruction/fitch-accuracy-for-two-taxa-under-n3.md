# Fitch accuracy for two taxa under N3

The Fitch algorithm can be run on the data of only two taxa of a rooted binary ultrametric tree. This page gives how accurately such a pair recovers the root state of a three-state character under the symmetric model $N_3$.

**Setting.** $T$ is a rooted binary phylogenetic tree with root $\rho$ and leaf set $X$, *ultrametric* (equal expected number of substitutions from the root to every leaf). A character $f: X \to \mathcal{A}$, assigning a state to each leaf, evolves under the symmetric $3$-state model $N_3$ on alphabet $\mathcal{A}$, $|\mathcal{A}| = 3$: the root state is uniform on $\mathcal{A}$, and on each edge the probability $p_e$ of changing to any one specific other state is the same for all pairs of states, with $0\le p_e\le 1/3$ on every edge $e$. Let $p$ be the probability that a given leaf is in one specific state different from the root state, so a single leaf shows the root state with probability $1 - 2p$. The Fitch algorithm on the leaf data $f$ returns a set $\mathrm{MP}(f, T) \subseteq \mathcal{A}$ of most parsimonious root states; choosing uniformly from it gives the *reconstruction accuracy*

$$
RA(X) = \sum_{\alpha \in \mathcal{R} \subseteq \mathcal{A}} \frac{1}{|\mathcal{R}|}\, \mathbb{P}\big(\mathrm{MP}(f, T) = \mathcal{R} \mid \rho = \alpha\big),
$$

where $\alpha$ is the root state and the sum runs over the sets $\mathcal{R} \subseteq \mathcal{A}$ that contain $\alpha$. For two leaves $x_1, x_2 \in X$, $RA(\{x_1, x_2\})$ is the same quantity when the Fitch algorithm is applied only to the restriction of $f$ to $\{x_1, x_2\}$, on the subtree of $T$ joining them, the root state still being the state of $\rho$.

**Proposition.** For every rooted binary ultrametric tree under $N_3$, $RA(\{x_1, x_2\}) = 1 - 2p$ for any two taxa $x_1, x_2 \in X$.

## Depends on

- [Fitch's algorithm](../../../small-parsimony-problem/fitch.md)

## Proof depends on

- [Fitch's algorithm](../../../small-parsimony-problem/fitch.md)

## Expansion

For two leaves below the root, conditionally independent given $\rho$, Fitch returns the common state if they agree and both states otherwise. With $q = 1 - 2p$, the root is recovered with weight $1$ when both leaves show it (probability $q^2$) and with weight $\tfrac12$ when exactly one does (probability $2q \cdot 2p$), so $RA = q^2 + 2qp = q$, the single-leaf value.

## Sources

- L. Herbst, M. Fischer, "On the accuracy of ancestral sequence reconstruction for ultrametric trees with parsimony", arXiv:1706.06085 (2017): Appendix, Proposition 2 (and Corollary 3 for $|X| = 2$). <https://doi.org/10.48550/arXiv.1706.06085> Published version: Bulletin of Mathematical Biology 80 (2018) 864–879, <https://doi.org/10.1007/s11538-018-0407-5>.
