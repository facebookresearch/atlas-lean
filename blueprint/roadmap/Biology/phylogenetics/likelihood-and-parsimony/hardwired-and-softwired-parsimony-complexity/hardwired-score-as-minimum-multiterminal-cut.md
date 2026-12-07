# Hardwired score as minimum multiterminal cut

This page compares two minimisation problems on a phylogenetic network that carries a character on its leaves. The first is the hardwired parsimony score, which counts state changes along edges. The second is the size of a smallest edge set that separates the groups of leaves that share a state.

Let $N$ be a phylogenetic network on a finite set $X$ (rooted: a directed acyclic graph with one root, no indegree-1 outdegree-1 nodes and leaves bijectively labelled by $X$; or unrooted: a connected undirected graph without degree-2 nodes and with leaves labelled by $X$). Write $E(N)$ for its edge set. A $p$-state character is a map $\alpha: X \to \{1,\dots,p\}$. An extension $\tau$ of $\alpha$ assigns states in $\{1,\dots,p\}$ to all nodes of $N$ and agrees with $\alpha$ on $X$. The **hardwired parsimony score** is

$$
PS_{\mathrm{hw}}(N,\alpha) = \min_{\tau} \sum_{(u,v) \in E(N)} \mathbf{1}[\tau(u) \neq \tau(v)],
$$

the minimum over extensions $\tau$ of the number of edges of $N$ whose endpoints receive different states. Here $\mathbf{1}[\tau(u) \neq \tau(v)]$ is $1$ if $\tau(u) \neq \tau(v)$ and $0$ otherwise. When $N$ is a tree the hardwired score is the ordinary small-parsimony score.

Let $G$ be the undirected graph obtained from $N$ by merging, for each $i = 1,\dots,p$, all leaves $x$ with $\alpha(x) = i$ into a single terminal $\gamma_i$. Edge directions are ignored. A multiterminal cut of $(G,\{\gamma_1,\dots,\gamma_p\})$ is a set $E'$ of edges of $G$ whose removal places all terminals in different connected components. $|E'|$ is the number of edges in $E'$.

**Theorem.** Let $N$, $\alpha$ and $G$ be as above. Then
$$
PS_{\mathrm{hw}}(N,\alpha) = \min\{|E'| : E' \text{ is a multiterminal cut of } (G,\{\gamma_1,\dots,\gamma_p\})\}.
$$

## Depends on

- [Fitch's algorithm](../small-parsimony-problem/fitch.md)

## Proof depends on

None.

## Expansion

The edges changing state in an optimal extension separate any two terminals of different states, so they form a multiterminal cut. Conversely, label every node by the state of the terminal in its component after removing a minimum cut (and any fixed state for components without a terminal). This is an extension whose changes lie inside the cut.

## Sources

- Mareike Fischer, Leo van Iersel, Steven Kelk, Celine Scornavacca, On computing the maximum parsimony score of a phylogenetic network, arXiv:1302.2430 (2013). <https://doi.org/10.48550/arXiv.1302.2430>. Published version: SIAM Journal on Discrete Mathematics 29(1) (2015), 559–585, <https://doi.org/10.1137/140959948>; Theorem 3.1 of the arXiv version.
