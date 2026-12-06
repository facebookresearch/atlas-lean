# Rozenman–Vadhan derandomized graph squaring

Given a $D$-regular graph $G$ on $N$ vertices and a $d$-regular graph $H$ on $D$ vertices, the derandomized square $G \circledS H$ is a $(D \cdot d)$-regular graph on the same $N$ vertices whose two-step walks are correlated by an edge of $H$.

## Definition

Let $G$ be a $D$-regular multigraph on vertex set $[N]$ specified by a rotation map $\mathrm{Rot}_G : [N] \times [D] \to [N] \times [D]$, and let $H$ be a $d$-regular multigraph on vertex set $[D]$ specified by $\mathrm{Rot}_H : [D] \times [d] \to [D] \times [d]$, where $N, D, d \ge 1$. The *derandomized square* $G \circledS H$ is the $(D \cdot d)$-regular multigraph on the same vertex set $[N]$ whose rotation map $\mathrm{Rot}_{G \circledS H}$ on $[N] \times ([D] \times [d])$ acts on $(v, (i_1, j_1))$ by:

1. setting $(u, i_2) = \mathrm{Rot}_G(v, i_1)$,
2. setting $(i_3, j_2) = \mathrm{Rot}_H(i_2, j_1)$, and
3. setting $(w, i_4) = \mathrm{Rot}_G(u, i_3)$ and outputting $(w, (i_4, j_2))$.

Because $\mathrm{Rot}_G$ and $\mathrm{Rot}_H$ are involutions, $\mathrm{Rot}_{G \circledS H}$ is an involution, so $G \circledS H$ is an undirected $(D \cdot d)$-regular multigraph on $[N]$.

## Depends on

- [Rotation map of a regular multigraph](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/rotation-map.md)
- [Square of a rotation map](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/square.md)

## Proof depends on

- [Rotation map of a regular multigraph](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/rotation-map.md)
- [Square of a rotation map](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/square.md)

## Sources

- E. Rozenman and S. Vadhan, "Derandomized squaring of graphs", *Proceedings of APPROX–RANDOM 2005*, LNCS 3624, pp. 436–447, 2005, Definition 3.1, [https://doi.org/10.1007/11538462_37](https://doi.org/10.1007/11538462_37).
- S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3):1–336, 2012, Section 4.3, [https://doi.org/10.1561/0400000010](https://doi.org/10.1561/0400000010).
