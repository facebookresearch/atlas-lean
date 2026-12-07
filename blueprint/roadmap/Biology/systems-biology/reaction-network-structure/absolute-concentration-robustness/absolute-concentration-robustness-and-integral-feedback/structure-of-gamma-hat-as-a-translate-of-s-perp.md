# Structure of Gamma-hat as a translate of S-perp

This page describes the shape of the set $\hat\Gamma_{ij}(\kappa)$ of a mass-action system. It compares this set with the orthogonal complement of the stoichiometric subspace, moved by one of its own elements.

Let a mass-action system have $d$ species, $m$ complexes $y_1,\dots,y_m \in \mathbb{Z}_{\ge 0}^d$ collected as the columns of $Y \in \mathbb{R}^{d\times m}$, and rate constants $\kappa$ with Laplacian $A(\kappa) \in \mathbb{R}^{m \times m}$, so that $\dot x = Y A(\kappa) \Lambda(x)$ with $\Lambda_k(x) = x^{y_k}$. Here $x^{y} = \prod_{l=1}^d x_l^{y_l}$. The number $\kappa_{kl} > 0$ is the rate constant of the reaction $y_k \to y_l$, and $\kappa_{kl} = 0$ if there is no such reaction. The Laplacian has entries $A(\kappa)_{kl} = \kappa_{lk}$ for $k \ne l$ and $A(\kappa)_{kk} = -\sum_{l} \kappa_{kl}$. A steady state is a vector $c \in \mathbb{R}^d_{\ge 0}$ with $Y A(\kappa)\Lambda(c) = 0$.

The reaction graph has the complexes as nodes and one directed edge $y_k \to y_l$ for each reaction. Its connected components are the linkage classes. A terminal strong component is a set $\mathcal{T}$ of complexes such that every complex reached by a directed path from a complex of $\mathcal{T}$ lies in $\mathcal{T}$, and any two distinct complexes of $\mathcal{T}$ are joined by directed paths in both directions. The stoichiometric subspace is $S = \operatorname{span}\{y_l - y_k : y_k \to y_l \text{ is a reaction}\}$, and $S^\perp$ is its orthogonal complement in $\mathbb{R}^d$. For $\hat\gamma \in \mathbb{R}^d$, $\hat\gamma + S^\perp = \{\hat\gamma + w : w \in S^\perp\}$.

For complexes $y_i, y_j$ define

$$
\Gamma_{ij}(\kappa) = \big\{ \gamma \in \mathbb{R}^{d+1} : \big(A(\kappa)^\top Y^\top \,\big|\, e_i\big)\,\gamma = e_j \big\},
$$

where $e_n$ is the $n$th canonical basis vector of $\mathbb{R}^m$ and $(M\,|\,v)$ is the matrix $M$ with the column $v$ added on the right. Let $\hat\Gamma_{ij}(\kappa)$ be the projection of $\Gamma_{ij}(\kappa)$ onto the first $d$ coordinates.

**Proposition.** $\hat\Gamma_{ij}(\kappa)$ contains $\hat\gamma + S^\perp$ for any $\hat\gamma \in \hat\Gamma_{ij}(\kappa)$, where $S$ is the stoichiometric subspace, with equality when some steady state $c$ has $c^{y_i} > 0$ and each linkage class contains exactly one terminal strong component.

## Sources

- Daniele Cappelletti, Ankit Gupta and Mustafa Khammash, *A hidden integral structure endows Absolute Concentration Robust systems with resilience to dynamical concentration disturbances*, arXiv:1910.05531, Proposition C.2 (Appendix C). <https://doi.org/10.48550/arXiv.1910.05531> Published version: Journal of The Royal Society Interface 17 (2020) 20200437, <https://doi.org/10.1098/rsif.2020.0437>.
