# NNI changes only the centre-edge labels

This page concerns the labels on the directed version of an unrooted gene tree, taken against a rooted species tree, and how they behave under one nearest-neighbour interchange. It asks which arc labels the interchange can alter.

Let $S$ be a rooted binary species tree, and let $a + b$ be the least common ancestor of nodes $a, b$ of $S$. Let $G$ be an unrooted binary gene tree: its internal nodes have degree 3 and its leaves are labelled by leaves of $S$. Replace each edge $\{v,w\}$ of $G$ by two arcs $\langle v, w \rangle$ and $\langle w, v \rangle$, and label the arc $\langle v, w \rangle$ with the least common ancestor in $S$ of the labels of the leaves on $v$'s side of the edge, that is, in the part of $G$ that contains $v$ after deleting $\{v,w\}$. These arcs with their labels form the **labelled arc graph** of $G$.

**Nearest-neighbour interchange.** Let $e_0 = \{u, u'\}$ be an edge of $G$ joining two internal nodes, where $u$ has the further neighbours $w_1, w_2$ and $u'$ has the further neighbours $w_3, w_4$. For $i = 1, \dots, 4$, let $e_i$ be the edge joining $w_i$ to $e_0$, and let $T_i$ be the subtree of $G$ hanging from $w_i$ away from $e_0$, rooted at $w_i$. Then $G = ((T_1,T_2),(T_3,T_4))$ with **centre edge** $e_0$. The interchange replaces $G$ by $G' = ((T_2,T_3),(T_1,T_4))$, whose centre edge $e_0'$ joins the roots of $(T_2,T_3)$ and $(T_1,T_4)$; for $i = 1, \dots, 4$, the edge $e_i'$ of $G'$ joins $w_i$ to $e_0'$, and every other edge of $G$ is also an edge of $G'$. An edge or arc of $G$ corresponds to the same edge or arc of $G'$, with $e_i$ corresponding to $e_i'$ for $i = 0, \dots, 4$ and arcs corresponding in the same direction. The labels of the centre edge are the labels of its two arcs.

**Lemma.** A nearest-neighbour interchange $((T_1,T_2),(T_3,T_4)) \mapsto ((T_2,T_3),(T_1,T_4))$ around an edge changes only the labels of the centre edge: every arc of $G'$ other than the two arcs of $e_0'$ has the same label as the corresponding arc of $G$.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

None.

## Expansion

An NNI swaps two subtrees across one edge, leaving every other arc's leaf set and hence label unchanged, which is why updates are local.

## Sources

- P. Górecki and O. Eulenstein, "Algorithms: simultaneous error-correction and rooting for gene tree reconciliation and the gene duplication problem", BMC Bioinformatics 13 (Suppl 10) (2012), S14, Methods, "Algorithm": Definition 1 and Lemma 1, <https://doi.org/10.1186/1471-2105-13-s10-s14>, PMCID: PMC3382441.
