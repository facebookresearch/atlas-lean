# Binary hardwired parsimony is polynomial-time

This page asks how hard it is to compute the hardwired parsimony score of a phylogenetic network when the character on its leaves takes only two states.

Let $N$ be a phylogenetic network on a finite set $X$ (rooted: a directed acyclic graph with one root, no indegree-1 outdegree-1 nodes and leaves bijectively labelled by $X$; or unrooted: a connected undirected graph without degree-2 nodes and with leaves labelled by $X$). Write $E(N)$ for its edge set. A $p$-state character is a map $\alpha: X \to \{1,\dots,p\}$, and it is binary when $p = 2$. An extension $\tau$ of $\alpha$ assigns states in $\{1,\dots,p\}$ to all nodes of $N$ and agrees with $\alpha$ on $X$. The **hardwired parsimony score** is

$$
PS_{\mathrm{hw}}(N,\alpha) = \min_{\tau} \sum_{(u,v) \in E(N)} \mathbf{1}[\tau(u) \neq \tau(v)],
$$

the minimum over extensions $\tau$ of the number of edges of $N$ whose endpoints receive different states. Here $\mathbf{1}[\tau(u) \neq \tau(v)]$ is $1$ if $\tau(u) \neq \tau(v)$ and $0$ otherwise.

Let $G$ be the undirected graph obtained from $N$ by merging, for each $i = 1,\dots,p$, all leaves $x$ with $\alpha(x) = i$ into a single terminal $\gamma_i$. For $p = 2$, $G$ has two terminals $s = \gamma_1$ and $t = \gamma_2$. An $s$-$t$ cut is a set of edges of $G$ whose removal leaves no path from $s$ to $t$. A minimum $s$-$t$ cut is one with the fewest edges.

**Theorem.** For a binary character ($p = 2$) the hardwired score is computable in polynomial time, as a minimum $s$-$t$ cut.

## Depends on

None.

## Proof depends on

- [Hardwired score as minimum multiterminal cut](hardwired-score-as-minimum-multiterminal-cut.md)

## Sources

- Mareike Fischer, Leo van Iersel, Steven Kelk, Celine Scornavacca, On computing the maximum parsimony score of a phylogenetic network, arXiv:1302.2430 (2013). <https://doi.org/10.48550/arXiv.1302.2430>. Published version: SIAM Journal on Discrete Mathematics 29(1) (2015), 559–585, <https://doi.org/10.1137/140959948>; Corollary 3.2 of the arXiv version.
