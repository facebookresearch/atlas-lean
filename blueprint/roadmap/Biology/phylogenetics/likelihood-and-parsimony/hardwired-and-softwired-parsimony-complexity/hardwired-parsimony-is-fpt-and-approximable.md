# Hardwired parsimony is FPT and approximable

This page asks which positive algorithmic guarantees exist for the hardwired parsimony score of a phylogenetic network and a character with any number of states: exact algorithms whose cost is controlled by the score, and polynomial-time approximations.

Let $N$ be a phylogenetic network on a finite set $X$ (rooted: a directed acyclic graph with one root, no indegree-1 outdegree-1 nodes and leaves bijectively labelled by $X$; or unrooted: a connected undirected graph without degree-2 nodes and with leaves labelled by $X$). Write $E(N)$ for its edge set. A $p$-state character is a map $\alpha: X \to \{1,\dots,p\}$. An extension $\tau$ of $\alpha$ assigns states in $\{1,\dots,p\}$ to all nodes of $N$ and agrees with $\alpha$ on $X$. The **hardwired parsimony score** is

$$
PS_{\mathrm{hw}}(N,\alpha) = \min_{\tau} \sum_{(u,v) \in E(N)} \mathbf{1}[\tau(u) \neq \tau(v)],
$$

the minimum over extensions $\tau$ of the number of edges of $N$ whose endpoints receive different states. Here $\mathbf{1}[\tau(u) \neq \tau(v)]$ is $1$ if $\tau(u) \neq \tau(v)$ and $0$ otherwise.

The score is fixed-parameter tractable in the score itself when an algorithm computes $PS_{\mathrm{hw}}(N,\alpha)$ in time $f(k)$ times a polynomial in the size of $N$, where $k = PS_{\mathrm{hw}}(N,\alpha)$ and $f$ is some function. For $c \ge 1$, a polynomial-time $c$-approximation is a polynomial-time algorithm whose output value is at least $PS_{\mathrm{hw}}(N,\alpha)$ and at most $c \cdot PS_{\mathrm{hw}}(N,\alpha)$.

**Theorem.** The hardwired score is fixed-parameter tractable in the score itself, and admits a polynomial-time $1.3438$-approximation for every $p$ and a $\tfrac{12}{11}$-approximation for $p = 3$.

## Depends on

None.

## Proof depends on

- [Hardwired score as minimum multiterminal cut](hardwired-score-as-minimum-multiterminal-cut.md)

## Expansion

The approximation ratios and the fixed-parameter algorithm are inherited from multiterminal cut and from multicut parameterized by cut size.

## Sources

- Mareike Fischer, Leo van Iersel, Steven Kelk, Celine Scornavacca, On computing the maximum parsimony score of a phylogenetic network, arXiv:1302.2430 (2013). <https://doi.org/10.48550/arXiv.1302.2430>. Published version: SIAM Journal on Discrete Mathematics 29(1) (2015), 559–585, <https://doi.org/10.1137/140959948>; Corollary 3.4 of the arXiv version.
