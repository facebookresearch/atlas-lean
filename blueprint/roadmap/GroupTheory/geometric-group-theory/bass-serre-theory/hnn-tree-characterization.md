# Bass–Serre tree characterization of HNN extensions

A group $G$ splits as an HNN extension over an isomorphism between subgroups of a base group if and only if $G$ acts without inversions on a tree $T$ with quotient a single loop, with base group $\operatorname{Stab}_G(v)$ and associated isomorphism given by conjugation by a loop-translating element $s \in G$.

**Theorem (Bass–Serre characterization of HNN extensions).**

1. (**From HNN extension to tree.**) Given an HNN extension $G = A *_\varphi$ with stable letter $s$ satisfying $s c s^{-1} = \varphi(c)$ for $c \in C_1$ (so $A \cap s A s^{-1} = s C_1 s^{-1} = C_2$), its Bass–Serre tree $T$ has vertices $G/A$ and oriented edges $G/C_2 \sqcup G/C_1$ (with the positive edge $g C_2$ joining $g A$ to $g s A$, equivalently its reverse $g C_1$ joining $g A$ to $g s^{-1} A$), on which $G$ acts without inversions with quotient a single loop, vertex stabilizers conjugate to $A$, and edge stabilizers conjugate to $C_2$ (and $C_1$).
2. (**From tree action to HNN extension.**) Conversely, if a group $G$ acts without inversions on a tree $T$ such that the quotient $G \backslash T$ is a single loop (one vertex orbit $G \cdot v$ and one geometric edge orbit $G \cdot \{e, \bar{e}\}$), choose a lift edge $e$ with $o(e) = v$ and an element $s \in G$ such that $t(e) = s \cdot v$. Setting $A = \operatorname{Stab}_G(v)$, $C_2 = \operatorname{Stab}_G(e) \le A$, and $C_1 = s^{-1} C_2 s = \operatorname{Stab}_G(s^{-1} e) \le A$ with conjugation isomorphism $\varphi(c) = s c s^{-1} : C_1 \xrightarrow{\sim} C_2$, the canonical map induces a group isomorphism

    $$
    A *_\varphi \xrightarrow{\;\sim\;} G.
    $$

**Proof outline.** Part (1) specializes the Bass–Serre universal covering tree to a single-loop graph of groups (where $\alpha_e(G_e) = C_1$, $\alpha_{\bar{e}}(G_e) = C_2$, and $g_e = s$). For part (2), the universal property of the HNN extension yields a homomorphism $\psi : A *_\varphi \to G$ and a $\psi$-equivariant covering morphism from the Bass–Serre tree of $A *_\varphi$ onto $T$, which is an isomorphism of trees because both trees have identical local edge stars ($A / C_2$ outgoing and $A / C_1$ incoming at $v$), forcing $\psi$ to be an isomorphism.

## Depends on

- [HNN extension of a group](../../free-groups/free-products/hnn-extension.md)
- [Britton's lemma for HNN extensions](../../free-groups/free-products/brittons-lemma.md)
- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)
- [Bass–Serre universal covering graph of a graph of groups](bass-serre-covering-tree.md)

## Proof depends on

- [The Bass–Serre universal covering graph is a tree](bass-serre-covering-graph-is-a-tree.md)
- [HNN extension of a group](../../free-groups/free-products/hnn-extension.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 5.4.
- Ross Geoghegan, *Topological Methods in Group Theory*, Graduate Texts in Mathematics 243, Springer, 2008, [DOI 10.1007/978-0-387-74614-2](https://doi.org/10.1007/978-0-387-74614-2), Chapter 6, Section 6.2.
- Lawk Mineh, *Geometric group theory*, Lecture 14 (January 2026), [lecture notes](https://lawk-mineh.github.io/files/course/Lecture_14.pdf), Section 1, Example 1.4 (on a single loop the fundamental group is an HNN extension).
