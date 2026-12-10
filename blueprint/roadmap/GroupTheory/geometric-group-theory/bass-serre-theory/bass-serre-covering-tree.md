# Bass–Serre universal covering graph of a graph of groups

The Bass–Serre universal covering graph $\widetilde{X}(\mathcal{G}, Y, T)$ of a graph of groups $(\mathcal{G}, Y)$ with fundamental group $G = \pi_1(\mathcal{G}, Y, T)$ has vertices $\bigsqcup_{v \in V(Y)} G / G_v$ and oriented edges $\bigsqcup_{e \in E(Y)} G / \alpha_{\bar{e}}(G_e)$, carrying a canonical inversion-free $G$-action whose quotient is $Y$.

Let $(\mathcal{G}, Y)$ be a graph of groups over a connected Serre graph $Y$, let $T \subseteq Y$ be a spanning tree, and write $G = \pi_1(\mathcal{G}, Y, T)$, viewing each vertex group $G_v$ as embedded in $G$ (by the Higgins–Serre normal form theorem) and letting $g_e \in G$ denote the image of $e \in E(Y)$ (with $g_e = 1$ for $e \in E(T)$, $g_{\bar{e}} = g_e^{-1}$, and $g_e \alpha_e(a) g_e^{-1} = \alpha_{\bar{e}}(a)$ for $a \in G_e$).

**Definition (Bass–Serre universal covering graph — Serre, Ch. I, §5.3).** Define the Serre graph $\widetilde{X} = \widetilde{X}(\mathcal{G}, Y, T)$ by:

1. **Vertices:** $V(\widetilde{X}) = \bigsqcup_{v \in V(Y)} (G / G_v) \times \{v\}$.
2. **Oriented edges:** $E(\widetilde{X})$ is the disjoint union over $e \in E(Y)$ of $(G / \alpha_{\bar{e}}(G_e)) \times \{e\}$.
3. **Origin, terminus, and reversal:** for an oriented edge $\tilde{e} = (g \alpha_{\bar{e}}(G_e), e) \in E(\widetilde{X})$,

    $$
    o(\tilde{e}) = (g G_{o(e)}, o(e)),
    \qquad
    t(\tilde{e}) = (g g_e G_{t(e)}, t(e)),
    \qquad
    \overline{\tilde{e}} = \bigl(g g_e \alpha_e(G_e),\, \bar{e}\bigr).
    $$

Well-definedness follows immediately from $g_e^{-1} \alpha_{\bar{e}}(a) g_e = \alpha_e(a) \in G_{t(e)}$, and $\overline{\overline{\tilde{e}}} = \tilde{e}$ holds since $g_e g_{\bar{e}} = 1$. Left multiplication by $G$ on cosets defines an **inversion-free** action of $G$ on $\widetilde{X}$ with quotient $G \backslash \widetilde{X} \cong Y$, vertex stabilizer $\operatorname{Stab}_G(g G_v, v) = g G_v g^{-1}$, and edge stabilizer $g \alpha_{\bar{e}}(G_e) g^{-1}$ at $\tilde{e}$.

## Depends on

- [Graph of groups](graph-of-groups.md)
- [Fundamental group of a graph of groups](fundamental-group-of-graph-of-groups.md)
- [Higgins–Serre normal form theorem for graphs of groups](normal-form-graph-of-groups.md)
- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)
- [Stabilizer of a point under a group action](../../permutation-groups/group-actions/stabilizer-group-action.md)

## Proof depends on

None.

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 5.3.
- Lawk Mineh, *Geometric group theory*, Lecture 14 (January 2026), [lecture notes](https://lawk-mineh.github.io/files/course/Lecture_14.pdf), Section 1, Definition 1.8 (the Bass–Serre tree of a graph of groups, whose vertex and edge stabilizers are the conjugates of the vertex and edge groups and whose quotient is the underlying graph).
