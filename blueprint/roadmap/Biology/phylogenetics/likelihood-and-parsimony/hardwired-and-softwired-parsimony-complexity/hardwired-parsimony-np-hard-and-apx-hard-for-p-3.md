# Hardwired parsimony NP-hard and APX-hard for p ≥ 3

This page asks how hard it is to compute, or to approximate, the hardwired parsimony score of a rooted or unrooted phylogenetic network when the character on its leaves takes three or more states.

Let $N$ be a phylogenetic network on a finite set $X$ (rooted: a directed acyclic graph with one root, no indegree-1 outdegree-1 nodes and leaves bijectively labelled by $X$; or unrooted: a connected undirected graph without degree-2 nodes and with leaves labelled by $X$). Write $E(N)$ for its edge set. A $p$-state character is a map $\alpha: X \to \{1,\dots,p\}$. An extension $\tau$ of $\alpha$ assigns states in $\{1,\dots,p\}$ to all nodes of $N$ and agrees with $\alpha$ on $X$. The **hardwired parsimony score** is

$$
PS_{\mathrm{hw}}(N,\alpha) = \min_{\tau} \sum_{(u,v) \in E(N)} \mathbf{1}[\tau(u) \neq \tau(v)],
$$

the minimum over extensions $\tau$ of the number of edges of $N$ whose endpoints receive different states. Here $\mathbf{1}[\tau(u) \neq \tau(v)]$ is $1$ if $\tau(u) \neq \tau(v)$ and $0$ otherwise.

**Theorem.** For $p \ge 3$ computing the hardwired score is NP-hard and APX-hard, for rooted and unrooted networks alike.

## Depends on

None.

## Proof depends on

- [Hardwired score as minimum multiterminal cut](hardwired-score-as-minimum-multiterminal-cut.md)

## Expansion

Hardness for $p \ge 3$ is the reverse reduction: from a multiterminal cut instance, replace each terminal by leaves of one state attached to its neighbours, suppress degree-2 nodes, and note that the score does not depend on edge orientation.

## Sources

- Mareike Fischer, Leo van Iersel, Steven Kelk, Celine Scornavacca, On computing the maximum parsimony score of a phylogenetic network, arXiv:1302.2430 (2013). <https://doi.org/10.48550/arXiv.1302.2430>. Published version: SIAM Journal on Discrete Mathematics 29(1) (2015), 559–585, <https://doi.org/10.1137/140959948>; Corollary 3.3 of the arXiv version.
