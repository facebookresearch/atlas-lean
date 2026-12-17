# Hypergraphs containing the control marker reduce to that marker

Let $n\ge 1$ and let $\Sigma$ be a finite alphabet. Use one node label and disjoint sets of edge labels: the letters of $\Sigma$, the tile indices $1,\ldots,n$, and the five control labels $\mathsf{start},\bowtie,\mathsf{scan},\mathsf{compare},\mathsf{success}$. The numbers of sources and targets, respectively, are $(1,1)$ for letters and indices, $(0,1)$ for $\mathsf{start}$, $(0,3)$ for $\mathsf{scan}$, $(0,2)$ for $\mathsf{compare}$, and $(0,0)$ for both $\bowtie$ and $\mathsf{success}$.

Use the following double-pushout rules, described by their effects on the host up to isomorphism. The first start rule replaces a $\mathsf{start}$-edge by a fresh $\bowtie$-edge and keeps its target node. In the presence of a $\bowtie$-edge, the garbage-collection rules permit deleting one letter, index, $\mathsf{scan}$, $\mathsf{compare}$, or $\mathsf{success}$ edge while keeping all nodes; deleting one of two distinct $\bowtie$-edges; or deleting one isolated node. A node is isolated if it occurs in no source or target list. These steps leave all other nodes and edges unchanged.

**Lemma.** Every finite hypergraph over this signature that contains a $\bowtie$-edge has a finite derivation using only these rules to the hypergraph with no nodes and exactly one edge, labeled $\bowtie$. The derivation may have length zero.

## Depends on

- [Hypergraph rewriting systems](hypergraph-rewriting-systems.md)

## Proof depends on

None.

## Sources

- Detlef Plump, "Hypergraph rewriting: critical pairs and undecidability of confluence", in M. R. Sleep, M. J. Plasmeijer and M. C. J. D. van Eekelen (eds.), Term Graph Rewriting: Theory and Practice, John Wiley & Sons, pp. 201–213 (1993), accepted version (https://eprints.whiterose.ac.uk/id/eprint/243833/), Section 15.4, first rule of $R_0$, rule schemata of $R_3$, and Lemma 15.4.3.
