# FPT uniform sampling of co-optimal SCJ labelings

This page concerns drawing, uniformly at random, one of the optimal solutions of the weighted SCJ labeling problem, which reconstructs consistent ancestral gene adjacencies on a species tree. It asks what this sampling costs in terms of the conflicting parts of an instance.

**Setting.** Genomes are encoded by *adjacencies*: unordered pairs $\{a,b\}$ of extremities (heads or tails) of distinct markers (genes) that are neighbors on a chromosome. A set of adjacencies is *consistent*, that is free of *conflicts*, if no extremity lies in two adjacencies. Given a rooted species tree $T = (V,E)$ with $n$ leaves labeled by consistent adjacency sets $\mathcal{A}_l$ of $N$ markers, a *labeling* $\lambda$ assigns to each node $v$ an adjacency set $\lambda(v)$, with $\lambda(l) = \mathcal{A}_l$ at each leaf $l$. The internal nodes are to be labeled with consistent adjacency sets.

**Weighted SCJ labeling problem.** Each candidate ancestral adjacency $a$ at internal node $v$ carries a weight $w_{v,a} \in [0,1]$. For a labeling $\lambda$, let $p_{v,a} = 1$ iff $a \in \lambda(v)$, and $c_{v,a} = 1$ iff $a$ is gained or lost on the branch above $v$. For $\alpha \in [0,1]$, an *optimal weighted SCJ labeling* is a conflict-free labeling minimizing

$$ D(\lambda,T) = \sum_{v,a}\Big(\alpha\,(1 - p_{v,a})\,w_{v,a} + (1 - \alpha)\,c_{v,a}\Big), $$

a convex combination of the weight of discarded ancestral adjacencies and the SCJ evolutionary cost. The *co-optimal labelings* of an instance are all its optimal weighted SCJ labelings. Uniform sampling draws one of them, each with the same probability.

**Global adjacency graph.** The *global adjacency graph* has all marker extremities as its vertices. It has an edge $\{a,b\}$ whenever some internal node has adjacency $\{a,b\}$ as a candidate. A connected component of this graph is *conflict-free* if it is a single edge, and *conflicting* otherwise. The adaptation of the Sankoff–Rousseau dynamic program solves the problem on each conflicting component. It labels each internal node with an assignment of no adjacency or one candidate adjacency to each extremity of the component. It computes, bottom-up, the minimum cost of the subtree below each node for each such label, and then backtracks from an optimal root label.

**Theorem.** Let $D$ be the maximum vertex degree and $M$ the maximum number of vertices of a conflicting component. Uniform sampling of co-optimal labelings has the same bounds as the adaptation of the Sankoff–Rousseau dynamic program that solves the problem, namely time $O\big(nN(1+D)^{2M}\big)$ and space $O\big(nN(1+D)^{M}\big)$.

## Sources

- Nina Luhmann, Manuel Lafond, Annelyse Thévenin, Aïda Ouangraoua, Roland Wittler and Cedric Chauve, "The SCJ small parsimony problem for weighted gene adjacencies (Extended version)", arXiv:1603.08819 (2016), Section 3, Theorem 4, <https://doi.org/10.48550/arXiv.1603.08819>.
