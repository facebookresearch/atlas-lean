# Equality subgraph and flow network of a price vector

Consider a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) with a finite set $A$ of goods, each in unit supply, a finite set $B$ of buyers with budgets $e_i > 0$ and utility rates $u_{ij} \ge 0$, every buyer having $u_{ij} > 0$ for some good. Let $p \in \mathbb{R}^A$ with every $p_j > 0$.

- The *bang per buck* of buyer $i$ is $\alpha_i = \max_j u_{ij}/p_j$.
- The *equality subgraph* $G(p)$ is the bipartite graph on $A \cup B$ with an edge between good $j$ and buyer $i$ when $u_{ij}/p_j = \alpha_i$.
- The network $N(p)$ has a source $s$, a sink $t$ and the nodes $A \cup B$. It has an arc from $s$ to each good $j$ of capacity $p_j$, an arc of infinite capacity from good $j$ to buyer $i$ for each edge of $G(p)$, and an arc from each buyer $i$ to $t$ of capacity $e_i$.
- $p$ satisfies the *Invariant* if the cut separating $\{s\}$ from all other nodes is a minimum $s$–$t$ cut of $N(p)$.

For $S \subseteq A$ let $m(S) = \sum_{j \in S} p_j$ and let $\Gamma(S)$ be the set of buyers adjacent in $G(p)$ to a good of $S$. For $T \subseteq B$ let $m(T) = \sum_{i \in T} e_i$.

## Depends on

- [Linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md)

## Proof depends on

None.

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 3, the bang per buck, the equality subgraph, the network $N(p)$ and the Invariant, and Section 5, the money $m$ and the neighborhood $\Gamma$. Locators are to the published article, read from the copy on the fourth author's university page, pages 22:6–22:8.
