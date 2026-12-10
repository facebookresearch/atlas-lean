# Maximal FP–ES differences given the total length

The Fair Proportion and Equal Splits indices share the total phylogenetic diversity of a rooted binary tree among its species. This page asks how far one index can exceed the other for one species, in absolute terms, when the total edge length of the tree is fixed, with or without a molecular clock.

**Setting.** Let $T$ be a rooted binary phylogenetic tree with leaf set $[n]$, root $\rho$ and edge lengths $l(e)>0$. For a leaf $i$ let $P(T;\rho,i)$ be the root-to-$i$ path. The two diversity indices apportioning the total phylogenetic diversity $\sum_e l(e)$ among species are

$$FP_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{n(e)},\qquad ES_T(i)=\sum_{e\in P(T;\rho,i)}\frac{l(e)}{\Pi(e,i)},$$

where $n(e)$ is the number of leaves below $e$ (Fair Proportion shares each edge equally among its descendants) and $\Pi(e,i)=2^{m}$ with $m$ the number of edges between $e$ and leaf $i$ (Equal Splits halves each edge's share at every branching point). The molecular clock condition (MC) requires all root-to-leaf path lengths to be equal. Let $L=\sum_e l(e)$ be the total length of $T$. Define $\Delta_n(FP-ES;L)$ and $\Delta_n(ES-FP;L)$ as the suprema of $FP_T(i)-ES_T(i)$ and $ES_T(i)-FP_T(i)$ over binary trees with $n$ leaves, leaves $i$ and positive edge lengths whose sum is $L$. Under (MC), these suprema are taken only over edge lengths that satisfy (MC).

**Theorem.** In terms of total length, $\Delta_n(FP-ES;L)=\lambda_nL$ with $\lambda_2=\lambda_3=0$, $\lambda_4=\tfrac1{12}$, $\lambda_5=\tfrac18$ and $\lambda_n=\tfrac{11}{80}$ for $n\ge6$; and $\Delta_n(ES-FP;L)=\big(\tfrac12-\tfrac1{n-1}\big)L$ for $n\ge3$. Under (MC) the same formulas hold with $L$ replaced by $L/2$.

## Expansion

With total length fixed the problem becomes maximizing a single coefficient difference $1/n(e)-1/\Pi(e,i)$, and the best configurations stabilize for $n\ge6$, giving $11/80$.

## Sources

- Kristina Wicke, Mike Steel, "Combinatorial properties of phylogenetic diversity indices", arXiv:1902.02463 (2019): Theorem 3, Parts (i) and (ii), Section 2. <https://doi.org/10.48550/arXiv.1902.02463> Published version: Journal of Mathematical Biology 80 (2019) 687–715, <https://doi.org/10.1007/s00285-019-01438-0>.
