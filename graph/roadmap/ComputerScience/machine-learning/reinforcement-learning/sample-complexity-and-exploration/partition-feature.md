# Partition features of a linear combination of base models

Let $\mathcal{S}$ and
$\mathcal{A}$ be sets, $K, d \in \mathbb{N}$, and let $\{X_i\}_{i \in [d]}$ be a partition of
$\mathcal{S} \times \mathcal{A}$: pairwise disjoint sets whose union is
$\mathcal{S} \times \mathcal{A}$ (some of them may be empty). Then:

1. for every pair $(s, a)$ the indicator vector $\big( \mathbb{1}[(s, a) \in X_i] \big)_{i \in [d]}$
lies in the probability simplex $\Delta_{d-1}$;
2. for the feature map $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ with
$\phi_i(s, a) = \mathbb{1}[(s, a) \in X_i]$, every real $K \times d$ matrix $W$ and every
$(s, a) \in X_i$, the weights $W\phi(s, a)$ are the $i$-th column of $W$, so the weights of the
linear combination $M(W)$ are constant on each cell;
3. every choice of a weight vector $c_i \in \Delta_{K-1}$ for each cell $X_i$ arises: there is
$W \in \mathcal{W}_0$ with $W\phi(s, a) = c_i$ for all $(s, a) \in X_i$ and all $i$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Example 2.3, for parts 1 and 3 (with this feature map the combination is a special case of Definition 2.1), and the paragraph before it, which states that the combination weights are constant within each group (part 2).
