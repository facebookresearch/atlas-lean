# Maximal FP–ES difference given the longest edge

The Fair Proportion and Equal Splits indices share the total phylogenetic diversity of a rooted binary tree among its species. This page asks how far the Fair Proportion index of one species can exceed its Equal Splits index when the longest edge length of the tree is fixed, and how this grows with the number of leaves $n$.

**Setting.** Let $T$ be a rooted binary phylogenetic tree with leaf set $[n]$, root $\rho$ and edge lengths $l(e)>0$. For a leaf $i$ let $P(T;\rho,i)$ be the root-to-$i$ path. The two diversity indices apportioning the total phylogenetic diversity $\sum_e l(e)$ among species are

$$FP_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{n(e)},\qquad ES_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{\Pi(e,i)},$$

where $n(e)$ is the number of leaves below $e$ (Fair Proportion shares each edge equally among its descendants) and $\Pi(e,i)=2^{m}$ with $m$ the number of edges between $e$ and leaf $i$ (Equal Splits halves each edge's share at every branching point). Let $l_{\max}=\max_e l(e)$ be the longest edge length. Define $\Delta_n(FP-ES;l_{\max})$ as the supremum of $FP_T(i)-ES_T(i)$ over binary trees with $n$ leaves, leaves $i$ and positive edge lengths whose longest edge has length $l_{\max}$. Here $o(1)$ is a term that tends to $0$ as $n\to\infty$.

**Theorem.** For $n\ge4$, $\Delta_n(FP-ES;l_{\max})=l_{\max}(\ln n+\gamma-2)+o(1)$, with $\gamma$ the Euler–Mascheroni constant.

## Expansion

For differences with bounded longest edge, setting all edges on the path to $l_{\max}$ in a caterpillar gives $\sum_m(1/(m+1)-2^{-m})$, a harmonic sum minus a geometric one, which produces $\ln n+\gamma-2$.

## Sources

- Kristina Wicke, Mike Steel, "Combinatorial properties of phylogenetic diversity indices", arXiv:1902.02463 (2019): Theorem 2, Part (i-a), Section 2. <https://doi.org/10.48550/arXiv.1902.02463> Published version: Journal of Mathematical Biology 80 (2019) 687–715, <https://doi.org/10.1007/s00285-019-01438-0>.
