# Bourque distance versus the Robinson–Foulds distance

This page asks how the Bourque distance of two labeled trees compares with their Robinson–Foulds distance and with their numbers of edges.

A **labeled tree** $S$ is a tree whose every node $v$ carries a nonempty set $\ell(v)$ of labels, different nodes carrying disjoint sets, and $L(S) = \bigcup_{v} \ell(v)$ is its label set. Each edge $e = (u, v)$ of $S$ induces the bipartition $P(e) = \{L(u), L(v)\}$ of $L(S)$, where $L(u)$ is the set of labels of the nodes nearer to $u$ than to $v$, and $L(v)$ the set of labels of the nodes nearer to $v$; $\mathcal{P}(S)$ is the set of these bipartitions. The **Robinson–Foulds distance** of labeled trees $S$ and $T$ is $\mathrm{RF}(S, T) = |\mathcal{P}(S) \,\triangle\, \mathcal{P}(T)|$. For labeled trees $S$ and $T$, $B(S, T)$ denotes their Bourque distance, defined on the page [Bourque distance](bourque-distance.md).

**Proposition.** Let $S$ and $T$ be labeled trees with $s$ and $t$ edges.

1. If $L(S) = L(T)$, then $B(S, T) = \mathrm{RF}(S, T) \ge |s - t|$.
2. If $L(S) \cap L(T) = \emptyset$, then $B(S, T) = \mathrm{RF}(S, T) = s + t$.
3. If $L(S) \ne L(T)$, then $\max(s, t) \le B(S, T) \le s + t$.

## Depends on

- [Bourque distance](bourque-distance.md)
- [Robinson–Foulds distance](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

- [Bourque distance](bourque-distance.md)
- [Robinson–Foulds distance](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Remarks

**The source's claims beyond the statement above.** For labeled trees of different sizes or with different label sets, the Robinson–Foulds distance is simply the total number of edges in the two trees, and so fails to capture their dissimilarity. (Jahn, Beerenwinkel and Zhang 2021, section "Generalizations of the RF distance for labeled trees on different label sets")

## Sources

- K. Jahn, N. Beerenwinkel and L. Zhang, "The Bourque distances for mutation trees of cancers", Algorithms for Molecular Biology 16 (2021), section "Bourque distances", Proposition 4, <https://doi.org/10.1186/s13015-021-00188-3>, PMCID: PMC8193869.
