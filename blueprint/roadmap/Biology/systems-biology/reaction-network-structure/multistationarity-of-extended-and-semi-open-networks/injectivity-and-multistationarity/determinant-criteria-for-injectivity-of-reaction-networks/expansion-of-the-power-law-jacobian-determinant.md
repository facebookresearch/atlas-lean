# Expansion of the power-law Jacobian determinant

This page describes the Jacobian determinant of the extended rate function of a network under power-law kinetics, seen as a polynomial in the rate constants. It asks for its degree and for the coefficient of each monomial in terms of the stoichiometric matrix and the kinetic order.

**Setting.** A network of interacting species with $n$ species and $m$ reactions has stoichiometric matrix $A \in \mathbb{R}^{n\times m}$ of rank $s$; concentrations evolve by $\dot{c} = AK(c)$, $c \in \mathbb{R}^n_{>0}$, where $\mathbb{R}^n_{>0}$ denotes the set of vectors in $\mathbb{R}^n$ whose entries are all positive. A power-law kinetics is

$$K_j(c) = k_j\,c^{v_j} = k_j\prod_{i=1}^n c_i^{v_{j,i}},\qquad k_j > 0,\ v_j \in \mathbb{R}^n,$$

specified by the rate vector $\kappa = (k_1,\dots,k_m)$ and the kinetic order matrix $V \in \mathbb{R}^{m\times n}$ with rows $v_j = (v_{j,1},\dots,v_{j,n})$; it is written $(\kappa, V)$.

**Extended rate function.** Reorder species so that $\operatorname{im}(A)^\perp$, the orthogonal complement of the image of $A$, of dimension $d = n - s$, has a reduced basis $\omega^1,\dots,\omega^d$ with $\omega^i_i = 1$ and $\omega^i_j = 0$ for $j \le d$, $j \ne i$. Define

$$\tilde{f}_K(c) = \big(\omega^1\cdot c,\dots,\omega^d\cdot c,\ (AK(c))_{d+1},\dots,(AK(c))_n\big),$$

where $\omega^i\cdot c$ is the dot product of $\omega^i$ and $c$, and $(AK(c))_i$ is the $i$-th entry of $AK(c)$. For $K = (\kappa, V)$ write $\tilde{f}_{\kappa,V} = \tilde{f}_K$. $J_c(\tilde{f}_{\kappa,V})$ is the Jacobian matrix of $\tilde{f}_{\kappa,V}$ at $c$, and $\det$ is the determinant.

**Notation.** For an index set $J \subseteq \{1,\dots,m\}$, $|J|$ is its number of elements, $\prod_{j\in J}k_j$ is the product of the rate constants $k_j$ over all $j$ in $J$, and $\sum_{j\in J}v_j$ is the sum of the rows $v_j$ of $V$ over all $j$ in $J$. The sum $\sum_{|I| = s}$ runs over all index sets $I \subseteq \{1,\dots,n\}$ with $|I| = s$ elements, and $\prod_{i\notin I}c_i$ is the product of the entries $c_i$ over all $i$ in $\{1,\dots,n\}$ that are not in $I$. $\mathbf{1}$ is the vector in $\mathbb{R}^n$ with all entries equal to $1$, and for $w \in \mathbb{R}^n$, $c^{w} = \prod_{i=1}^n c_i^{w_i}$. $A_{I,J}$ is the submatrix of $A$ with rows in $I$ and columns in $J$, and $V_{J,I}$ is the submatrix of $V$ with rows in $J$ and columns in $I$.

**Proposition.** For fixed kinetic order $V$ and $c \in \mathbb{R}^n_{>0}$, $\det J_c(\tilde{f}_{\kappa,V})$ is homogeneous of degree $s$ in $\kappa$ and linear in each $k_j$; the coefficient of $\prod_{j\in J}k_j$ ($|J| = s$) is

$$c^{-\mathbf{1} + \sum_{j\in J}v_j}\sum_{|I| = s}\det(A_{I,J})\det(V_{J,I})\prod_{i\notin I}c_i.$$

## Expansion

The Jacobian of the power-law rate function factors as $J_c(AK) = A\,\operatorname{diag}(K(c))\,V\,\operatorname{diag}(c)^{-1}$. A matrix-theoretic lemma shows $\det(\tilde{M}) = \sum_{|I|=s}\det(M_{I,I})$ when the columns of an $n\times n$ matrix $M$ lie in an $s$-dimensional space, where $\tilde{M}$ is built from $M$ as $\tilde{f}_K$ is built from $AK$ and $M_{I,I}$ is the principal submatrix with rows and columns in $I$. Cauchy–Binet turns each principal minor into $\sum_J \det(A_{I,J})\det(V_{J,I})\prod_{j\in J}K_j$, with $J$ running over index sets of size $s$.

## Sources

- Carsten Wiuf and Elisenda Feliu, "Power-Law Kinetics and Determinant Criteria for the Preclusion of Multistationarity in Networks of Interacting Species", SIAM Journal on Applied Dynamical Systems 12 (2013), 1685–1721, <https://doi.org/10.1137/120873388>; numbering as in arXiv:1202.3621: Proposition 8.2.
