# Bass–Serre subgroup theorem

Restricting the action of $G = \pi_1(\mathcal{G}, Y, T)$ on its Bass–Serre tree $\widetilde{X}$ to any subgroup $H \le G$ realizes $H$ as the fundamental group of a graph of groups whose vertex and edge groups are intersections $H \cap g G_v g^{-1}$ and $H \cap g \alpha_{\bar{e}}(G_e) g^{-1}$, yielding the Nielsen–Schreier and Kurosh subgroup theorems as immediate corollaries.

**Theorem (Bass–Serre Subgroup Theorem — Serre, Ch. I, §§3.3, 5.4–5.5).** Let $G = \pi_1(\mathcal{G}, Y, T)$ be the fundamental group of a graph of groups acting without inversions on its Bass–Serre tree $\widetilde{X}$, and let $H \le G$ be any subgroup.

1. (**General subgroup splitting — Theorem 13 applied to $H \curvearrowright \widetilde{X}$.**) Restricting the action of $G$ to $H$ yields an inversion-free action $H \curvearrowright \widetilde{X}$. By the Fundamental Theorem of Bass–Serre Theory, $H$ is isomorphic to the fundamental group of a quotient graph of groups $(\mathcal{H}, H \backslash \widetilde{X})$ whose vertex groups are indexed by double cosets $H g G_v \in H \backslash G / G_v$ with stabilizers $H \cap g G_v g^{-1}$, and whose edge groups are indexed by double cosets $H g \alpha_{\bar{e}}(G_e)$ with stabilizers $H \cap g \alpha_{\bar{e}}(G_e) g^{-1}$.
For a free product (trivial edge groups), item 1 gives the [Kurosh subgroup theorem](../../free-groups/free-products/kurosh-subgroup-theorem.md); for a free group, which acts freely on a tree, it gives the [Nielsen–Schreier theorem](../../free-groups/free-groups-and-actions-on-trees/nielsen-schreier-theorem.md) and the [Schreier index formula](../../free-groups/subgroups-of-free-groups/schreier-index-formula.md).

## Background

- [Nielsen–Schreier theorem](../../free-groups/free-groups-and-actions-on-trees/nielsen-schreier-theorem.md): the free-group case recovered in item (3).
- [Kurosh subgroup theorem](../../free-groups/free-products/kurosh-subgroup-theorem.md): the free-product case recovered in item (2).

## Depends on

- [Fundamental theorem of Bass–Serre theory](fundamental-theorem-of-bass-serre-theory.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

- [Fundamental theorem of Bass–Serre theory](fundamental-theorem-of-bass-serre-theory.md)
- [A group is free if and only if it acts freely on a tree](../../free-groups/free-groups-and-actions-on-trees/free-groups-are-the-groups-acting-freely-on-trees.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Sections 3.3–3.4, Section 5.4 (Theorem 13), and Section 5.5 (Theorem 14).
