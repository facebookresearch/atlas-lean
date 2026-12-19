# Conjugated Circuit Count Identity for Kekule Structures

A cycle of a graph is a conjugated circuit of exactly $2K(G-C)$ Kekule structures when it has even length, where $K$ counts perfect matchings and $G-C$ deletes the cycle's vertices; summing over cycles counts all conjugated circuits.

Let $G$ be a finite simple graph and, for any finite graph $H$, let $K(H)$ be the number of perfect matchings of $H$, with $K(H)=1$ when $H$ has no vertices. For a cycle $C$ of $G$ (a subgraph that is a cycle) write $G-C$ for the graph obtained by deleting all vertices of $C$. For a perfect matching $M$ of $G$ (a Kekule structure), $C$ is a conjugated circuit of $M$, or $M$-alternating, if $M\cap E(C)$ is a perfect matching of $C$, that is, the edges of $C$ alternate between $M$ and $E(G)\setminus M$.

Theorem. For every cycle $C$ of $G$,

$$
\#\lbrace M : M\ \text{a perfect matching of}\ G,\ C\ \text{is}\ M\text{-alternating}\rbrace=\begin{cases}2\,K(G-C) & \text{if } |V(C)| \text{ is even},\\ 0 & \text{if } |V(C)| \text{ is odd}.\end{cases}
$$

Consequently, summing over the set $\mathcal{C}_{\mathrm{even}}(G)$ of even cycles of $G$,

$$
\sum_{M}\#\lbrace C : C\ \text{is}\ M\text{-alternating}\rbrace=2\sum_{C\in\mathcal{C}_{\mathrm{even}}(G)}K(G-C),
$$

where the left sum runs over all perfect matchings $M$ of $G$ (both sides are $0$ if $G$ has none).

## Context

Randic's conjugated-circuit model expresses resonance energies of benzenoid hydrocarbons through the conjugated circuits occurring in their Kekule structures. The identity, used by Gutman and Randic, converts aggregate circuit counts into Kekule counts of subgraphs, which makes these quantities computable by matching recursions.

## Depends on

None.

## Proof depends on

None.

## Expansion

If $C$ is $M$-alternating then $M\cap E(C)$ covers every vertex of $C$, so no other edge of $M$ meets $V(C)$ and $M\setminus E(C)$ is a perfect matching of $G-C$. Conversely, a perfect matching of $C$ together with a perfect matching of $G-C$ is a perfect matching of $G$ in which $C$ is alternating, and these two maps are mutually inverse. A cycle has exactly two perfect matchings if its length is even and none if it is odd, giving the first formula; the second follows by double counting the pairs $(M,C)$ with $C$ an $M$-alternating cycle. Prerequisites: cycles of a finite graph as subgraphs (not as vertex sequences, to avoid counting rotations), perfect matchings of cycle graphs, restriction and disjoint union of matchings on complementary vertex sets, and finite double counting.

## Sources

- M. Randic, Aromaticity of polycyclic conjugated hydrocarbons, Chemical Reviews 103 (2003) 3449-3606. [doi:10.1021/cr9903656](https://doi.org/10.1021/cr9903656)
- I. Gutman, S. J. Cyvin, Introduction to the Theory of Benzenoid Hydrocarbons, Springer (1989), chapter on conjugated circuits. [doi:10.1007/978-3-642-87143-6](https://doi.org/10.1007/978-3-642-87143-6)
