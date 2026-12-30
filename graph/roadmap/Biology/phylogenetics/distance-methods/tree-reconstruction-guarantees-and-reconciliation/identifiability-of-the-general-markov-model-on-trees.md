# Consistency of maximum likelihood for the general Markov model on trees

Identifiability alone does not give consistency; Chang (1996, Theorem 5.1) proves it under stronger hypotheses than those of [full identifiability of the general Markov model](../../phylogenetic-invariants/general-markov-identifiability/identifiable-of-reconstructible-from-row.md) (Theorem 4.1).

Let $C$ be the number of states and $I$ the $C \times C$ identity matrix.
Call a set $\mathcal{A}$ of $C \times C$ matrices strongly reconstructible from rows if for every $M \in \mathcal{A}$ and every permutation matrix $R \ne I$ the row-permuted matrix $RM$ does not lie in the closure $\overline{\mathcal{A}}$ of $\mathcal{A}$ in $\mathbb{R}^{C \times C}$. (Reconstructibility from rows, used in Theorem 4.1, only asks $RM \notin \mathcal{A}$.) Consider a class $\{P_\theta : \theta \in \Theta\}$ of Markov models on trees with a fixed set $T$ of terminal nodes, where $\theta$ consists of the topology, the marginal distribution at a specified node and the edge transition matrices, such that

1. every topology is bifurcating (nondegenerate), so that $\Theta$ is a subset of a single Euclidean space; a tree that merely has no nodes of degree $2$, such as the star on four leaves, is excluded;
2. for each model the marginal distribution at some node is positive at every state;
3. every edge transition matrix is invertible, is not a permutation matrix, and belongs to a fixed class $\mathcal{A}$ that is strongly reconstructible from rows.

Let $X^1, X^2, \ldots$ be i.i.d. copies of the vector of states at all nodes under $P_\theta$, and let $\hat\theta_n$ be a maximum likelihood estimate from the terminal-node states of $X^1, \ldots, X^n$. Then for every $\theta \in \Theta$, $P_\theta(\hat\theta_n \to \theta \text{ as } n \to \infty) = 1$: maximum likelihood recovers the topology and the edge transition matrices almost surely in the limit.

## Depends on

- [Binary phylogenetic tree](../neighbor-joining/is-binary-phylogenetic-tree.md)
- [Markov random field on a tree](../../phylogenetic-invariants/general-markov-identifiability/is-tree-markov-field.md)
- [Node marginal](../../phylogenetic-invariants/general-markov-identifiability/marginal.md)
- [Edge transition matrix](../../phylogenetic-invariants/general-markov-identifiability/transition.md)
- [Reconstructibility from rows](../../phylogenetic-invariants/general-markov-identifiability/reconstructible-from-rows.md)
- [Chang's conditions on marginals and transitions](../../phylogenetic-invariants/general-markov-identifiability/satisfies-chang-conditions.md)
- [Joint distribution at the terminal nodes](../../phylogenetic-invariants/general-markov-identifiability/terminal-dist.md)
- [Likelihood of an iid sample](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/iid-likelihood.md)
- [Maximum likelihood estimator](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/is-maximum-likelihood-estimator.md)

## Proof depends on

- [Full identifiability of the general Markov model](../../phylogenetic-invariants/general-markov-identifiability/identifiable-of-reconstructible-from-row.md)
- [Additivity of the LogDet distance along a path](../pulley-principle-logdet-distances-and-felsenstei/paralinear-path-prod.md)
- [Buneman split index and split weights of a tree metric](../neighbor-joining/buneman-split-index-and-split-weights-of-a-tree.md)
- [Pairwise compatible splits determine a unique unrooted X-tree](../neighbor-joining/pairwise-compatible-splits-determine-a-unique-un.md)
- [Strong law for pairwise independent columns with a common law](../../gtr-identifiability-and-estimation/consistency-of-minimum-distance-gtr-estimators/ae-tendsto-empirical-freq.md)
- [Weighted AM–GM inequality](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md)
- [Wald's argmax theorem for an upper semicontinuous limit on a compact set](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/tendsto-of-tendsto-uniformly-on.md)

## Expansion

1. Compactness of the Euclidean closure $\overline{\Theta}$ of the bounded, possibly nonclosed parameter space and continuity of the terminal distribution on $\overline{\Theta}$.
2. Strong reconstructibility from rows for the diagonal-largest-in-column class, and an example of a class that is reconstructible but not strongly reconstructible from rows.
3. Identifiability against the closure: for each $\theta \in \Theta$, the only point of $\overline{\Theta}$ with the same terminal distribution as $\theta$ is $\theta$ itself.
4. Strong consistency of maximum likelihood on a finite observation space (Chang, Lemma 5.1).
5. Degenerate (multifurcating) true topologies, with a metric identifying them with bifurcating models having identity matrices on some edges, as a separate statement.

## Sources

- J. T. Chang, Full reconstruction of Markov models on evolutionary trees: identifiability and consistency, Math. Biosci. 137 (1996), 51–73, Theorems 4.1 and 5.1. <https://doi.org/10.1016/s0025-5564(96)00075-2>
