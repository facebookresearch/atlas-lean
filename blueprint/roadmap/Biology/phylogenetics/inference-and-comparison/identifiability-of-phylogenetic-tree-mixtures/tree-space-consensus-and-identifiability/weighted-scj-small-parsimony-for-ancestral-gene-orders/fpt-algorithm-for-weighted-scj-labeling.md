# FPT algorithm for weighted SCJ labeling

This page concerns an exact algorithm for the weighted SCJ labeling problem, which reconstructs consistent ancestral gene adjacencies on a species tree. It asks how the running time and memory of that algorithm depend on the size and the vertex degrees of the conflicting parts of an instance.

**Setting.** Genomes are encoded by *adjacencies*: unordered pairs $\{a,b\}$ of extremities (heads or tails) of distinct markers (genes) that are neighbors on a chromosome. A set of adjacencies is *consistent*, that is free of *conflicts*, if no extremity lies in two adjacencies. Given a rooted species tree $T = (V,E)$ with $n$ leaves labeled by consistent adjacency sets $\mathcal{A}_l$ of $N$ markers, a *labeling* $\lambda$ assigns to each node $v$ an adjacency set $\lambda(v)$, with $\lambda(l) = \mathcal{A}_l$ at each leaf $l$. The internal nodes are to be labeled with consistent adjacency sets.

**Weighted SCJ labeling problem.** Each candidate ancestral adjacency $a$ at internal node $v$ carries a weight $w_{v,a} \in [0,1]$. For a labeling $\lambda$, let $p_{v,a} = 1$ iff $a \in \lambda(v)$, and $c_{v,a} = 1$ iff $a$ is gained or lost on the branch above $v$. For $\alpha \in [0,1]$, an *optimal weighted SCJ labeling* is a conflict-free labeling minimizing

$$ D(\lambda,T) = \sum_{v,a}\Big(\alpha\,(1 - p_{v,a})\,w_{v,a} + (1 - \alpha)\,c_{v,a}\Big), $$

a convex combination of the weight of discarded ancestral adjacencies and the SCJ evolutionary cost.

**Global adjacency graph.** The *global adjacency graph* has all marker extremities as its vertices. It has an edge $\{a,b\}$ whenever some internal node has adjacency $\{a,b\}$ as a candidate. A connected component of this graph is *conflict-free* if it is a single edge, and *conflicting* otherwise.

**Sankoff–Rousseau dynamic program.** Let $L$ be a set of possible node labels and $d(x,y)$ a cost between labels. The program computes, bottom-up for each node $u$ and label $x$, the cost $C(x,u) = \sum_{v \text{ child of } u} \min_{y \in L}\big(C(y,v) + d(x,y)\big)$. At a leaf $u$, $C(x,u) = 0$ if $\lambda(u) = x$ and $C(x,u) = \infty$ otherwise. It then backtracks from a root label of minimum cost. The adaptation is applied to each conflicting component. A label of an internal node $v$ assigns to each extremity of the component either no adjacency or one candidate adjacency of $v$ incident to it. The cost between two labels is infinite if one label is invalid. A label is invalid when it assigns an adjacency to one of its extremities but not to the other, or when it creates a conflict. Otherwise, the cost is given by the objective $D(\lambda,T)$.

**Theorem.** With $D$ the maximum vertex degree and $M$ the maximum number of vertices of a conflicting component, an adaptation of the Sankoff–Rousseau dynamic program solves the problem in time $O\big(nN(1+D)^{2M}\big)$ and space $O\big(nN(1+D)^{M}\big)$.

## Expansion

Within a component, each node's label is one of at most $(1+D)^{M}$ joint states (each extremity paired with one neighbor or none), and Sankoff–Rousseau runs over these states with cost $O(r^2)$ per node for $r$ states.

## Sources

- Nina Luhmann, Manuel Lafond, Annelyse Thévenin, Aïda Ouangraoua, Roland Wittler and Cedric Chauve, "The SCJ small parsimony problem for weighted gene adjacencies (Extended version)", arXiv:1603.08819 (2016), Section 3, Theorem 3, <https://doi.org/10.48550/arXiv.1603.08819>.
