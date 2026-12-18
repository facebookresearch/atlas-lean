# Fernandez-Procacci Improved Cluster-Expansion Criterion

For an abstract polymer gas, the cluster expansion converges absolutely whenever each activity is bounded by a positive weight divided by the partition function of polymers incompatible with the given one, a condition weaker than those of Kotecky-Preiss and Dobrushin.

Let $\mathcal P$ be a countable set with a symmetric, reflexive incompatibility relation $\not\sim$ (so $\gamma\not\sim\gamma$ for all $\gamma$), and let $\rho:\mathcal P\to\mathbb{C}$ be activities. For $\gamma\in\mathcal P$ let $\mathcal P_\gamma=\{\gamma'\in\mathcal P:\gamma'\not\sim\gamma\}$. For $\mu:\mathcal P\to(0,\infty)$ and $\mathcal S\subseteq\mathcal P$ put

$$
\Xi_{\mathcal S}(\mu)=\sum_{\substack{S\subseteq\mathcal S\ \text{finite}\\ \text{pairwise compatible}}}\ \prod_{\gamma'\in S}\mu_{\gamma'} ,
$$

the empty set contributing $1$. Define the Ursell function $U(\gamma_1)=1$ and, for $n\ge2$, $U(\gamma_1,\dots,\gamma_n)=\sum_{G}\prod_{\{i,j\}\in G}(-\mathbf 1\{\gamma_i\not\sim\gamma_j\})$, summed over connected graphs $G$ on $\{1,\dots,n\}$, and for $\gamma_0\in\mathcal P$

$$
\Pi_{\gamma_0}(|\rho|)=\sum_{n\ge1}\frac{1}{(n-1)!}\sum_{(\gamma_2,\dots,\gamma_n)\in\mathcal P^{n-1}}|U(\gamma_0,\gamma_2,\dots,\gamma_n)|\,|\rho_{\gamma_0}|\prod_{i=2}^n|\rho_{\gamma_i}| .
$$

**Theorem.** Suppose $\Xi_{\mathcal P_\gamma}(\mu)<\infty$ and $|\rho_\gamma|\le\mu_\gamma/\Xi_{\mathcal P_\gamma}(\mu)$ for every $\gamma\in\mathcal P$. Then $\Pi_{\gamma_0}(|\rho|)\le\mu_{\gamma_0}$ for every $\gamma_0\in\mathcal P$. In particular, for every finite $\Lambda\subseteq\mathcal P$ the series $\ln\Xi_\Lambda(\rho)=\sum_{n\ge1}\frac1{n!}\sum_{(\gamma_1,\dots,\gamma_n)\in\Lambda^n}U(\gamma_1,\dots,\gamma_n)\prod_i\rho_{\gamma_i}$ converges absolutely, uniformly in $\Lambda$ after division by $\sum_{\gamma\in\Lambda}\mu_\gamma$.

## Context

Polymer-gas cluster expansions control low-activity and low-temperature phases of lattice and continuum models, including lattice gases and Pirogov-Sinai contours. The criterion is sharp for a single self-incompatible polymer and strictly improves the Kotecky-Preiss and Dobrushin conditions, since $\Xi_{\mathcal P_\gamma}(\mu)\le\exp\sum_{\gamma'\in\mathcal P_\gamma}\mu_{\gamma'}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Use the Penrose tree-graph identity to write $|U(\gamma_1,\dots,\gamma_n)|$ as the number of Penrose trees in the incompatibility graph, that is, spanning trees satisfying Penrose's admissibility conditions. Penrose trees rooted at $\gamma_0$ satisfy the extra constraint that siblings are mutually compatible, so the rooted tree sum is dominated by a tree-generating function in which each vertex's children form a compatible family in $\mathcal P_\gamma$. The resulting fixed-point inequality $T_{\gamma}\le|\rho_\gamma|\,\Xi_{\mathcal P_\gamma}(T)$ is solved by induction on tree depth under the hypothesis, giving $\Pi_{\gamma_0}\le\mu_{\gamma_0}$. Prerequisites include the Penrose partition of connected graphs, the rooted-tree generating-function recursion, and monotone convergence for the countable sums.

## Sources

- [R. Fernandez and A. Procacci, Cluster expansion for abstract polymer models. New bounds from an old approach, Commun. Math. Phys. 274 (2007) 123-140](https://doi.org/10.1007/s00220-007-0279-2)
