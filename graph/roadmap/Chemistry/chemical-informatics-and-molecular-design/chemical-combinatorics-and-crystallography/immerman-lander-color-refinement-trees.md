# Color Refinement Identifies Trees

Color refinement, the one-dimensional Weisfeiler-Leman procedure, distinguishes every finite tree from every non-isomorphic finite graph; equivalently each tree is characterized up to isomorphism by a sentence of two-variable counting logic.

For a finite simple graph $G$ with vertex set $V(G)$, color refinement computes colorings $c^{(0)}_G,c^{(1)}_G,\dots$ with $c^{(0)}_G$ constant and $c^{(t+1)}_G(v)=\bigl(c^{(t)}_G(v),\{\{c^{(t)}_G(w):w\text{ adjacent to }v\}\}\bigr)$, where $\{\{\cdot\}\}$ denotes a multiset. Applying this simultaneously to $G$ and $H$ (on their disjoint union), color refinement distinguishes $G$ and $H$ if for some $t\geq0$ there is a color whose number of occurrences in $c^{(t)}_G$ differs from that in $c^{(t)}_H$. Let $C^2$ be first-order logic in the language of graphs using only two variables, possibly reused, together with counting quantifiers $\exists^{\geq k}$ for all $k\geq1$.

**Theorem.** Let $T$ be a finite tree and $H$ a finite simple graph. If $H$ is not isomorphic to $T$, then color refinement distinguishes $T$ and $H$. Equivalently, for every finite tree $T$ there is a $C^2$ sentence $\varphi_T$ such that for every finite simple graph $H$, $H\models\varphi_T$ if and only if $H\cong T$.

## Context

Color refinement is the principle behind Morgan-type extended-connectivity labeling of molecular graphs and many graph neural networks; this theorem shows it is a complete isomorphism test for acyclic structures, while the Cai-Furer-Immerman construction shows completeness fails for general graphs.

## Depends on

None.

## Proof depends on

None.

## Expansion

The equivalence of the two formulations is the Immerman-Lander theorem that color refinement and $C^2$ have the same distinguishing power, proved by an Ehrenfeucht-Fraisse bijective pebble game with two pebbles. For the main claim, if refinement does not distinguish $T$ and $H$ then they have the same number of vertices and edges, and the stable colorings induce equitable partitions with identical parameters; using the stable coloring one shows $H$ has no cycle because a cycle in $H$ would yield, in the universal cover computed by refinement, a color class structure inconsistent with the tree's finite unfolding, so $H$ is a forest with $|V|-1$ edges, hence a tree. Two trees with the same stable refinement data are isomorphic by induction on height from a center, since the multiset of colors of children determines rooted subtrees. Key sub-lemmas are the pebble-game characterization of $C^2$, equitable partitions and their universal covers, and the center lemma for trees.

## Sources

- [N. Immerman, E. Lander, Describing graphs: a first-order approach to graph canonization, in Complexity Theory Retrospective, Springer (1990) 59-81](https://doi.org/10.1007/978-1-4612-4478-3_5)
