# NP-hardness of weighted SCJ labeling

This page concerns the computational complexity of the weighted SCJ labeling problem, a small parsimony problem that reconstructs consistent ancestral gene adjacencies on a species tree by trading Single-Cut-or-Join (SCJ) cost against adjacency weights. It asks how hard the problem is when the trade-off parameter $\alpha$ is close to 1.

**Setting.** Genomes are encoded by *adjacencies*: unordered pairs $\{a,b\}$ of extremities (heads or tails) of distinct markers (genes) that are neighbors on a chromosome. A set of adjacencies is *consistent*, that is free of *conflicts*, if no extremity lies in two adjacencies. Given a rooted species tree $T = (V,E)$ with $n$ leaves labeled by consistent adjacency sets $\mathcal{A}_l$ of $N$ markers, a *labeling* $\lambda$ assigns to each node $v$ an adjacency set $\lambda(v)$, with $\lambda(l) = \mathcal{A}_l$ at each leaf $l$. The internal nodes are to be labeled with consistent adjacency sets.

**Weighted SCJ labeling problem.** Each candidate ancestral adjacency $a$ at internal node $v$ carries a weight $w_{v,a} \in [0,1]$, for instance from ancient DNA reads or a probabilistic analysis of adjacency evolution. For a labeling $\lambda$, let $p_{v,a} = 1$ iff $a \in \lambda(v)$, and $c_{v,a} = 1$ iff $a$ is gained or lost on the branch above $v$. For $\alpha \in [0,1]$, an *optimal weighted SCJ labeling* is a conflict-free labeling minimizing

$$ D(\lambda,T) = \sum_{v,a}\Big(\alpha\,(1 - p_{v,a})\,w_{v,a} + (1 - \alpha)\,c_{v,a}\Big), $$

a convex combination of the weight of discarded ancestral adjacencies and the SCJ evolutionary cost.

**Maximum Intersection Matching Problem.** Let $G_1$ and $G_2$ be two graphs on the same vertex set. A *perfect matching* of a graph is a set of its edges such that every vertex lies in exactly one edge of the set. The problem asks for a perfect matching in $G_1$ and a perfect matching in $G_2$ such that the number of edges common to both matchings is maximized.

**Theorem.** The weighted SCJ labeling problem is NP-hard for every $\alpha$ with $33/34 < \alpha < 1$, via the NP-completeness of a Maximum Intersection Matching Problem. That is, the hardness follows from a polynomial-time reduction from the Maximum Intersection Matching Problem to the weighted SCJ labeling problem.

## Sources

- Nina Luhmann, Manuel Lafond, Annelyse Thévenin, Aïda Ouangraoua, Roland Wittler and Cedric Chauve, "The SCJ small parsimony problem for weighted gene adjacencies (Extended version)", arXiv:1603.08819 (2016), Section 2, Theorem 1, <https://doi.org/10.48550/arXiv.1603.08819>.
