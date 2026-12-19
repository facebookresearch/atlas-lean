# Mincheva-Roussel theorem: bipartite-graph cycle conditions necessary for multistability and oscillations in biochemical networks

The coefficients of the characteristic polynomial of a reaction network's Jacobian are sums over cycle families of its bipartite species-reaction graph; if no cycle has positive stoichiometric product, every coefficient is nonnegative.

Let $x'=Sv(x)$ with stoichiometric matrix $S\in\mathbb R^{n\times m}$ and $C^1$ rates satisfying $\partial v_j/\partial x_i\ge0$ if species $i$ is a reactant of reaction $j$ and $\partial v_j/\partial x_i=0$ otherwise; $J=S\,Dv(x)$. Write $\det(\lambda I-J)=\lambda^n+a_1\lambda^{n-1}+\dots+a_n$, so $a_k$ is the sum of the principal minors of order $k$ of $-J$. A cycle of the species-reaction graph is a cyclic sequence $C=(i_1,j_1,i_2,j_2,\dots,i_l,j_l)$ of distinct species $i_s$ and distinct reactions $j_s$ with $S_{i_sj_s}\ne0$ and species $i_{s+1}$ a reactant of $j_s$ (indices mod $l$); its stoichiometric product is $\pi(C)=\prod_{s=1}^{l}S_{i_sj_s}$, and $C$ is critical if $\pi(C)>0$.

**Theorem (Mincheva and Roussel, 2007).** Under the hypotheses above, for $1\le k\le n$, $a_k$ is a sum over vertex-disjoint families $\mathcal F$ of cycles covering exactly $k$ species, of the terms displayed, where each cycle weight $w(C)=\prod_s\partial v_{j_s}/\partial x_{i_{s+1}}\ge0$; consequently, if the graph has no critical cycle, then $a_k(x)\ge0$ for every $k$ and every state $x$:

$$
a_k=\sum_{\mathcal F}\ \prod_{C\in\mathcal F}\bigl(-\pi(C)\bigr)\,w(C),\qquad \text{no critical cycle}\ \implies\ a_k\ge0\ \ (1\le k\le n).
$$

The expansion follows from the Cauchy-Binet formula $\det(-J)_{I,I}=\sum_K\det(-S)_{I,K}\det(Dv)_{K,I}$ and the Leibniz formula: a pair of bijections $I\to K\to I$ composes to a permutation of $I$ whose cycles are cycles of the graph, and its sign $(-1)^{k-c}$ combines with $(-1)^k$ from $-S$ into a factor $-1$ per cycle. For example $X\to\emptyset$ gives $\pi=-1$ and $a_1>0$, while $X\to2X$ gives $\pi=1$ and $a_1<0$. Nonnegative coefficients alone do not exclude a zero eigenvalue; conservation laws force $a_n=0$, and the criterion is then applied to the Jacobian restricted to a stoichiometric class.

## Depends on

None.

## Proof depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Species-reaction graph, cycles and their stoichiometric products and rate weights.
2. Cauchy-Binet and Leibniz expansion of the principal minors of -J into cycle families.
3. Sign of each family and the nonnegativity criterion in the absence of critical cycles.
4. Use for excluding sign changes of the restricted determinant, with the zero-eigenvalue caveat.

## Sources

- [M. Mincheva and M. R. Roussel, *Graph-theoretic methods for the analysis of chemical and biochemical networks. I. Multistability and oscillations in ordinary differential equation models*, Journal of Mathematical Biology 55(1) (2007), 61-86.](https://doi.org/10.1007/s00285-007-0099-1)
