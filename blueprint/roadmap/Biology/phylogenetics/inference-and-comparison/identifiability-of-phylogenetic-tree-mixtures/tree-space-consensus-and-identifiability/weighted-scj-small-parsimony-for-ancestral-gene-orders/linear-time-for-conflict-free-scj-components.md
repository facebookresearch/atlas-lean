# Linear time for conflict-free SCJ components

This page concerns the weighted SCJ labeling problem on one connected component of the global adjacency graph that has no conflict, that is, a component that consists of a single candidate adjacency. It asks what it costs to solve the instance restricted to such a component.

**Setting.** Genomes are encoded by *adjacencies*: unordered pairs $\{a,b\}$ of extremities (heads or tails) of distinct markers (genes) that are neighbors on a chromosome. A set of adjacencies is *consistent*, that is free of *conflicts*, if no extremity lies in two adjacencies. Given a rooted species tree $T = (V,E)$ with $n$ leaves labeled by consistent adjacency sets $\mathcal{A}_l$ of $N$ markers, a *labeling* $\lambda$ assigns to each node $v$ an adjacency set $\lambda(v)$, with $\lambda(l) = \mathcal{A}_l$ at each leaf $l$. The internal nodes are to be labeled with consistent adjacency sets.

**Weighted SCJ labeling problem.** Each candidate ancestral adjacency $a$ at internal node $v$ carries a weight $w_{v,a} \in [0,1]$. For a labeling $\lambda$, let $p_{v,a} = 1$ iff $a \in \lambda(v)$, and $c_{v,a} = 1$ iff $a$ is gained or lost on the branch above $v$. For $\alpha \in [0,1]$, an *optimal weighted SCJ labeling* is a conflict-free labeling minimizing

$$ D(\lambda,T) = \sum_{v,a}\Big(\alpha\,(1 - p_{v,a})\,w_{v,a} + (1 - \alpha)\,c_{v,a}\Big), $$

a convex combination of the weight of discarded ancestral adjacencies and the SCJ evolutionary cost.

**Global adjacency graph.** The *global adjacency graph* has all marker extremities as its vertices. It has an edge $\{a,b\}$ whenever some internal node has adjacency $\{a,b\}$ as a candidate. Each connected component defines an instance restricted to it. That instance has the same tree, the extremities of the component as its extremities, and the edges of the component as its candidate adjacencies. A component is *conflict-free* if it is a single edge.

**Proposition.** In the weighted SCJ labeling problem, conflict-free components (a single edge) are solved in $O(n)$: an optimal labeling of the instance restricted to such a component is computed in time $O(n)$, where $n$ is the number of leaves of $T$.

## Expansion

The SCJ cost is additive over adjacencies, so without conflicts each adjacency evolves independently, and Fitch–Sankoff on a single binary character per adjacency is optimal.

## Sources

- Nina Luhmann, Manuel Lafond, Annelyse Thévenin, Aïda Ouangraoua, Roland Wittler and Cedric Chauve, "The SCJ small parsimony problem for weighted gene adjacencies (Extended version)", arXiv:1603.08819 (2016), Section 3, Application to the Weighted SCJ Labeling Problem, <https://doi.org/10.48550/arXiv.1603.08819>.
