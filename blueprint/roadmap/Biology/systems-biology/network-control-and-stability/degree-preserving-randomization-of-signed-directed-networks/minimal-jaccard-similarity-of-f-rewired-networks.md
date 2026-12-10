# Minimal Jaccard similarity of F-rewired networks

This page asks how similar a directed signed network stays to its F-rewired version. In that version, the two bipartite networks induced by its positive and negative edges are each rewired with the number of switching steps that the relative-error bound gives.

Let $G = (V, E)$ be a directed signed network (DSN). Each edge is a triplet $(a, b, *)$, where $a$ is the source node, $b$ is the target node and $* \in \{+, -\}$ is the sign label of the edge. The transformation $f$ maps $G$ to the pair $f(G) = (B^+, B^-)$ of bipartite networks $B^* = (S^*, D^*, E^*)$, with $* \in \{+, -\}$. Here $S^* = \{v \in V : \exists (v, x, *) \in E\}$, $D^* = \{v \in V : \exists (x, v, *) \in E\}$ and $E^* = \{(s, d) : s \in S^*,\ d \in D^*,\ (s, d, *) \in E\}$. Its inverse $f^{-1}$ maps a pair $(B_1, B_2)$ with $B_i = (S_i, D_i, E_i)$ to the DSN with node set $S_1 \cup S_2 \cup D_1 \cup D_2$. Its edges are $(s, d, +)$ for $(s, d) \in E_1$ and $(s, d, -)$ for $(s, d) \in E_2$. $R^+$ and $R^-$ are versions of $B^+$ and $B^-$ rewired by the switching algorithm. For $* \in \{+, -\}$, $N^*$ is the $\delta$-form bound of [Switching-step bound for bipartite rewiring](switching-step-bound-for-bipartite-rewiring.md) applied to $B^*$, so $N^* = \frac{|E^*|(1-d^*)}{2p_r^*}\ln\frac{1-d^*}{\delta}$. In this formula, $d^* = |E^*|/(|S^*||D^*|)$ is the density of $B^*$, $p_r^*$ is the probability that a switching step on $B^*$ succeeds, and $\delta$ is the relative error.

**Similarity of signed networks.** For two DSNs $G = (V, E)$ and $\mathcal{H} = (V, F)$ with $|E| = |F|$ and $x = |E \cap F|$, the Jaccard index is

$$J(G, \mathcal{H}) = \frac{|E \cap F|}{|E \cup F|} = \frac{x}{2|E| - x}.$$

**Proposition.** If $R^+$ and $R^-$ are obtained from the positive and negative bipartite networks $B^+, B^-$ of $G$ by $N^+$ and $N^-$ switching steps computed from the $\delta$-form bound for each, then $J(G, f^{-1}(R^+, R^-))$ is (asymptotically) minimized.

## Depends on

- [Functional-connectivity-preserving rewiring via bipartite networks](functional-connectivity-preserving-rewiring-via-bipartite-networks.md)
- [Switching-step bound for bipartite rewiring](switching-step-bound-for-bipartite-rewiring.md)

## Proof depends on

- [Switching-step bound for bipartite rewiring](switching-step-bound-for-bipartite-rewiring.md)

## Expansion

For the proposition, $f^{-1}$ maps common positive edges to common edges of $B^+$ and $R^+$, and it does the same for negative edges, so $x = x^+ + x^-$. Each step count drives its own overlap to its minimum. Because $J = x/(2|E| - x)$ is increasing in $x$, $J$ is minimized as well.

## Sources

- F. Iorio, M. Bernardo-Faura, A. Gobbi, T. Cokelaer, G. Jurman and J. Saez-Rodriguez, "Efficient randomization of biological networks while preserving functional characterization of individual nodes", BMC Bioinformatics 17 (2016), 542, Methods (Convergence criteria for signed directed networks, Proposition 2), <https://doi.org/10.1186/s12859-016-1402-1> (PMC5168876).
