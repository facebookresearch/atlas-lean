# Triplet score change of one SPR move-down

This page compares the triplet-similarity score of a supertree before and after the smallest subtree prune and regraft (SPR) move, which slides a subtree one step down past a neighbouring pair of siblings. It asks which triplet counts that change in score depends on.

Trees are rooted and fully binary. For a node $u$ of a tree $T$, $T_u$ is the subtree rooted at $u$ and $\mathrm{Le}(T_u)$ is its leaf set. Nodes are pairwise non-nested when none of them is a descendant of another. For a rooted tree $T$ let $\mathrm{Tr}(T)$ be the set of rooted triplets $ab|c$ it displays. For a profile $P = (T_1, \dots, T_n)$ of rooted input trees and a supertree $T$ on all their leaves, the triplet-similarity score is $S(P, T) = \sum_{i=1}^n |\mathrm{Tr}(T_i) \cap \mathrm{Tr}(T)|$.

Here $[\![ \varphi ]\!]$ is $1$ if the statement $\varphi$ is true and $0$ otherwise. Let $\sigma_P(ab|c) = \sum_i [\![ ab|c \in \mathrm{Tr}(T_i)]\!]$ count input trees displaying $ab|c$, extended to pairwise disjoint leaf sets by $\sigma_P(AB|C) = \sum_{a\in A, b \in B, c\in C}\sigma_P(ab|c)$. For pairwise non-nested nodes $u, v, w$ of $T$ let $\sigma_{P,T}(uv|w) = \sigma_P(\mathrm{Le}(T_u)\mathrm{Le}(T_v)|\mathrm{Le}(T_w))$. An **immediate triplet** $yz \bowtie v$ at node $v$ means $y, z$ are siblings whose parent is a sibling of $v$.

For a node $v$ and a node $y$ outside $T_v$, $\mathrm{SPR}_T(v, y)$ is the tree obtained from $T$ in two steps. First, prune the subtree $T_v$ by removing the edge above $v$ and suppressing the former parent of $v$. Second, regraft $T_v$ onto the edge above $y$, which is subdivided by a new node whose children are $y$ and $v$.

**Lemma.** If $yz \bowtie v$ is an immediate triplet in $T$ and $T' = \mathrm{SPR}_T(v, y)$ regrafts $T_v$ onto the edge above $y$, then

$$S(P,T') - S(P,T) = \sigma_{P,T}(vy|z) - \sigma_{P,T}(yz|v).$$

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Triplet supertree problem](triplet-supertree-problem.md)

## Proof depends on

None.

## Expansion

Moving $T_v$ one step down past $z$ changes the resolution of only the triplets with one leaf in each of $T_v$, $T_y$, $T_z$: they switch from $yz|v$ to $vy|z$, which is the lemma.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Triplet supertree heuristics for the tree of life", BMC Bioinformatics 10 (Suppl 1): S8 (2009), Lemma 2 (Eq. 2), <https://doi.org/10.1186/1471-2105-10-s1-s8>, PMCID PMC2648750.
