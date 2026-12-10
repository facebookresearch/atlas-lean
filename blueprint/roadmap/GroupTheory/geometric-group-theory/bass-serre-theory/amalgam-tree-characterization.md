# Bass–Serre tree characterization of amalgamated free products

A group $G$ splits as an amalgamated free product $G \cong G_u *_{G_e} G_v$ (where $G_u, G_v, G_e$ are the stabilizers of an edge $e$ and its endpoints $u, v$ with their canonical inclusions) if and only if $G$ acts without inversions on a tree $T$ with quotient a single segment lifted to $e$.

**Theorem (Serre, Ch. I, §4.1, Theorems 6 and 7).**

1. (**From amalgam to tree — Theorem 7.**) Given an amalgamated free product $G = A *_C B$ (with injective embeddings $C \hookrightarrow A$ and $C \hookrightarrow B$), its Bass–Serre tree $T$ has vertex set $G/A \sqcup G/B$ and geometric edge set $G/C$ (joining $gA$ to $gB$), on which $G$ acts without inversions with quotient a single segment (one geometric edge $e_0$ joining $u_0 = 1 \cdot A$ to $v_0 = 1 \cdot B$) and stabilizers $\operatorname{Stab}_G(u_0) = A$, $\operatorname{Stab}_G(v_0) = B$, and $\operatorname{Stab}_G(e_0) = C$.
2. (**From tree action to amalgam — Theorem 6.**) Conversely, if a group $G$ acts without inversions on a tree $T$ such that a single edge $e$ with endpoints $u = o(e), v = t(e)$ is a strict fundamental domain for $G \backslash T$, then the inclusions $\operatorname{Stab}_G(e) \hookrightarrow \operatorname{Stab}_G(u)$ and $\operatorname{Stab}_G(e) \hookrightarrow \operatorname{Stab}_G(v)$ induce a group isomorphism

    $$
    \operatorname{Stab}_G(u) *_{\operatorname{Stab}_G(e)} \operatorname{Stab}_G(v) \xrightarrow{\;\sim\;} G.
    $$

**Proof outline.** Part (1) is the specialization of the Bass–Serre universal covering tree to a single-edge graph of groups. For part (2), write $G_u = \operatorname{Stab}_G(u)$, $G_v = \operatorname{Stab}_G(v)$, $G_e = \operatorname{Stab}_G(e)$, set $G' = G_u *_{G_e} G_v$, and let $T'$ be its Bass–Serre tree from (1). The universal property of the amalgamated free product gives a homomorphism $\psi : G' \to G$ and a $\psi$-equivariant morphism of trees $f : T' \to T$ mapping the base edge isomorphically onto $e$. Checking local bijection on incident edges at $u$ and $v$ (via the cosets $\operatorname{Stab}_G(u) / \operatorname{Stab}_G(e)$ and $\operatorname{Stab}_G(v) / \operatorname{Stab}_G(e)$) shows $f$ is a covering map between trees, hence a graph isomorphism, which forces $\psi$ to be a group isomorphism.

## Depends on

- [Amalgamated free product (pushout of groups)](../../free-groups/free-products/amalgamated-free-product.md)
- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)
- [Bass–Serre universal covering graph of a graph of groups](bass-serre-covering-tree.md)

## Proof depends on

- [The Bass–Serre universal covering graph is a tree](bass-serre-covering-graph-is-a-tree.md)
- [Amalgamated free product (pushout of groups)](../../free-groups/free-products/amalgamated-free-product.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 4.1, Theorems 6 and 7.
- Lawk Mineh, *Geometric group theory*, Lecture 14 (January 2026), [lecture notes](https://lawk-mineh.github.io/files/course/Lecture_14.pdf), Section 1, Example 1.3 (on a single edge with distinct endpoints the fundamental group is an amalgamated free product) and the proof of Theorem 1.14 (a free product as the fundamental group of a single-edge graph of groups with trivial edge group).
