# Molecular-clock FP–ES bound given longest edge

The Fair Proportion and Equal Splits indices share the total phylogenetic diversity of a rooted binary tree among its species. This page asks how far the Fair Proportion index of one species can exceed its Equal Splits index when the longest edge length is fixed and the edge lengths satisfy a molecular clock.

**Setting.** Let $T$ be a rooted binary phylogenetic tree with leaf set $[n]$, root $\rho$ and edge lengths $l(e)>0$. For a leaf $i$ let $P(T;\rho,i)$ be the root-to-$i$ path. The two diversity indices apportioning the total phylogenetic diversity $\sum_e l(e)$ among species are

$$FP_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{n(e)},\qquad ES_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{\Pi(e,i)},$$

where $n(e)$ is the number of leaves below $e$ (Fair Proportion shares each edge equally among its descendants) and $\Pi(e,i)=2^{m}$ with $m$ the number of edges between $e$ and leaf $i$ (Equal Splits halves each edge's share at every branching point). The molecular clock condition (MC) requires all root-to-leaf path lengths to be equal. Let $l_{\max}=\max_e l(e)$ be the longest edge length. Define $\Delta_n(FP-ES;l_{\max})$ as the supremum of $FP_T(i)-ES_T(i)$ over binary trees with $n$ leaves, leaves $i$ and positive edge lengths whose longest edge has length $l_{\max}$. Under (MC), this supremum is taken only over edge lengths that satisfy (MC).

**Theorem.** Let $n\ge4$. Under (MC), $\Delta_n(FP-ES;l_{\max})<\frac{2}{\ln2}\,l_{\max}$.

## Sources

- Kristina Wicke, Mike Steel, "Combinatorial properties of phylogenetic diversity indices", arXiv:1902.02463 (2019): Theorem 2, Part (ii), Section 2. <https://doi.org/10.48550/arXiv.1902.02463> Published version: Journal of Mathematical Biology 80 (2019) 687–715, <https://doi.org/10.1007/s00285-019-01438-0>.
