# Maximal ES–FP difference given the longest edge

The Fair Proportion and Equal Splits indices share the total phylogenetic diversity of a rooted binary tree among its species. This page asks how far the Equal Splits index of one species can exceed its Fair Proportion index when the longest edge length of the tree is fixed, for each $n$ and over all $n$.

**Setting.** Let $T$ be a rooted binary phylogenetic tree with leaf set $[n]$, root $\rho$ and edge lengths $l(e)>0$. For a leaf $i$ let $P(T;\rho,i)$ be the root-to-$i$ path. The two diversity indices apportioning the total phylogenetic diversity $\sum_e l(e)$ among species are

$$FP_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{n(e)},\qquad ES_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{\Pi(e,i)},$$

where $n(e)$ is the number of leaves below $e$ (Fair Proportion shares each edge equally among its descendants) and $\Pi(e,i)=2^{m}$ with $m$ the number of edges between $e$ and leaf $i$ (Equal Splits halves each edge's share at every branching point). Let $l_{\max}=\max_e l(e)$ be the longest edge length. Define $\Delta_n(ES-FP;l_{\max})$ as the supremum of $ES_T(i)-FP_T(i)$ over binary trees with $n$ leaves, leaves $i$ and positive edge lengths whose longest edge has length $l_{\max}$. Here $\sup_n$ is the supremum over all numbers of leaves $n$.

**Theorem.** For $n\ge4$, $\Delta_n(ES-FP;l_{\max})<l_{\max}$ and $\sup_n\Delta_n(ES-FP;l_{\max})=l_{\max}$.

## Sources

- Kristina Wicke, Mike Steel, "Combinatorial properties of phylogenetic diversity indices", arXiv:1902.02463 (2019): Theorem 2, Part (i-b), Section 2. <https://doi.org/10.48550/arXiv.1902.02463> Published version: Journal of Mathematical Biology 80 (2019) 687–715, <https://doi.org/10.1007/s00285-019-01438-0>.
