# Maximal ratios between the FP and ES indices

The Fair Proportion and Equal Splits indices share the total phylogenetic diversity of a rooted binary tree among its species. This page asks how large the ratio of one index to the other can be for one species, over all binary trees with $n$ leaves and all positive edge lengths, with or without a molecular clock.

**Setting.** Let $T$ be a rooted binary phylogenetic tree with leaf set $[n]$, root $\rho$ and edge lengths $l(e)>0$. For a leaf $i$ let $P(T;\rho,i)$ be the root-to-$i$ path. The two diversity indices apportioning the total phylogenetic diversity $\sum_e l(e)$ among species are

$$FP_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{n(e)},\qquad ES_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{\Pi(e,i)},$$

where $n(e)$ is the number of leaves below $e$ (Fair Proportion shares each edge equally among its descendants) and $\Pi(e,i)=2^{m}$ with $m$ the number of edges between $e$ and leaf $i$ (Equal Splits halves each edge's share at every branching point). The molecular clock condition (MC) requires all root-to-leaf path lengths to be equal. Define $\Delta_n(FP/ES)$ and $\Delta_n(ES/FP)$ as the suprema of $FP_T(i)/ES_T(i)$ and $ES_T(i)/FP_T(i)$ over binary trees with $n$ leaves, leaves $i$ and positive edge lengths. Under (MC), these suprema are taken only over edge lengths that satisfy (MC).

**Theorem.** For $n\ge3$,

$$\Delta_n(FP/ES)=\frac{2^{n-2}}{n-1},\qquad \Delta_n(ES/FP)=\frac{n-1}{2},$$

and these values remain the same under (MC).

## Expansion

Both indices are linear in the edge lengths, so ratios are extremized by concentrating length on one edge of the path to $i$; the extreme coefficients $1/n(e)$ versus $1/\Pi(e,i)$ occur on a caterpillar, where an edge $m$ steps above a cherry leaf has $n(e)=m+1$ but $\Pi(e,i)=2^{m}$ for that leaf, or the reverse for the leaf at the far end.

## Sources

- Kristina Wicke, Mike Steel, "Combinatorial properties of phylogenetic diversity indices", arXiv:1902.02463 (2019): Theorem 1, Section 2. <https://doi.org/10.48550/arXiv.1902.02463> Published version: Journal of Mathematical Biology 80 (2019) 687–715, <https://doi.org/10.1007/s00285-019-01438-0>.
