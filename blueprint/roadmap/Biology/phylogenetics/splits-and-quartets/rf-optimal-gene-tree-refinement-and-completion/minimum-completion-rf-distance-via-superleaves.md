# Minimum completion RF distance via superleaves

This page concerns completing a binary gene tree that is missing taxa. Given a binary reference tree and a binary gene tree on a subset of its taxa, how small can the Robinson–Foulds distance to the reference tree be after the missing taxa are added? The page describes this minimum in terms of the superleaves of the reference tree.

**Setting.** Let $T$ be a binary reference (species) tree on the taxon set $S$, and let $t$ be an unrooted singly-labelled binary gene tree on $R\subseteq S$. Deleting an edge of an unrooted singly-labelled tree splits its leaf set into two non-empty parts, which is the bipartition of that edge. $C(\cdot)$ is the set of bipartitions of a tree. For two singly-labelled trees on the same leaf set, the Robinson–Foulds distance $\mathrm{RF}$ is the number of bipartitions present in only one of them. $T|_R$ is the restriction of $T$ to $R$, which is the minimal subgraph of $T$ connecting the leaves in $R$, with nodes of degree two suppressed. An edge is shared by $T|_R$ and $t$ if its bipartition restricted to $R$ lies in $C(T|_R)\cap C(t)$, and unique otherwise. Adding the missing taxa to $t$ gives a binary tree $T'$ on $S$ with $T'|_R=t$.

**Superleaves.** The backbone of $T$ with respect to $t$ is the set of edges on paths between leaves of $R$. Deleting it splits $T$ into pieces. The pieces that contain taxa of $S\setminus R$ are superleaves. A superleaf is of **Type I** if the backbone edge it hangs from is shared by $T|_R$ and $t$, and of **Type II** otherwise.

**Theorem.** For binary $t$, the minimum RF distance achievable by adding the missing taxa is $\mathrm{RF}(T,T')=\mathrm{RF}(T|_R,t)+2m$, where $T'$ is a tree obtained by adding the missing taxa that reaches this minimum, and $m$ is the number of Type II superleaves of $T$ with respect to $t$ (Equation 1).

## Depends on

- [Robinson–Foulds distance](../splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

None.

## Expansion

Equation 1 splits the completed distance into the restricted disagreement and a penalty of two per Type II superleaf.

## Sources

- S. Christensen, E. K. Molloy, P. Vachaspati, A. Yammanuru, T. Warnow, "Non-parametric correction of estimated gene trees using TRACTION", Algorithms for Molecular Biology 15:1 (2020), Equation 1 and Definition 1 (restating a result of the OCTAL paper), <https://doi.org/10.1186/s13015-019-0161-8>, PMCID: PMC6942343.
