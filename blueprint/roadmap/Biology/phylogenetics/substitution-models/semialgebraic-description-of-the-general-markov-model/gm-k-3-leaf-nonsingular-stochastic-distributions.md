# GM(k) 3-leaf nonsingular stochastic distributions

This page describes, for any number $k$ of states, which $k\times k\times k$ tensors arise as leaf distributions of the general Markov model GM($k$) on the 3-leaf tree from nonsingular stochastic parameters, by polynomial equalities and inequalities built from quadratic forms in the tensor entries.

**Model.** Let $T$ be the tree with leaves $1,2,3$ joined to a central root $r$. The $k$-state general Markov model GM($k$) assigns a root distribution $\boldsymbol\pi = (\pi_1,\dots,\pi_k)$ and $k\times k$ matrices $M_1, M_2, M_3$ on the three edges. The parameters are *stochastic* if $\boldsymbol\pi$ has nonnegative entries summing to $1$ and each $M_e$ is a Markov matrix (nonnegative entries, rows summing to $1$). The joint distribution of the leaf states is the $k\times k\times k$ tensor

$$ P(i,j,\ell) = \sum_{m=1}^k \pi_m\, M_1(m,i)\, M_2(m,j)\, M_3(m,\ell), \qquad \text{i.e. } P = \mathrm{Diag}(\boldsymbol\pi)\cdot(M_1,M_2,M_3), $$

where $\mathrm{Diag}(\mathbf v)$ is the diagonal tensor with entry $v_m$ at position $(m,m,m)$ and zeros elsewhere, and for a tensor $Q$ and $k\times k$ matrices $g_1,g_2,g_3$, $(Q\cdot(g_1,g_2,g_3))(i,j,\ell) = \sum_{a,b,c} Q(a,b,c)\,g_1(a,i)\,g_2(b,j)\,g_3(c,\ell)$. Parameters are *nonsingular* if every node marginal (the distribution $\boldsymbol\pi$ of the root state and the distribution $\boldsymbol\pi M_e$ of the state at leaf $e$) has no zero entry and every $M_e$ is invertible.

**Notation.** Let $\mathbf 1 = (1,\dots,1)$. The $GL(k,\mathbb C)^3$-orbit of $\mathrm{Diag}(\mathbf 1)$ is the set of tensors $\mathrm{Diag}(\mathbf 1)\cdot(g_1,g_2,g_3)$ with $g_1,g_2,g_3$ invertible complex $k\times k$ matrices. For a tensor $P$ write $P_{\cdot\cdot+}$, $P_{\cdot+\cdot}$, $P_{+\cdot\cdot}$ for the $k\times k$ matrices obtained by summing over the third, second, first index (for example $P_{\cdot\cdot+}(i,j) = \sum_\ell P(i,j,\ell)$), and $P_{i\cdot\cdot}$, $P_{\cdot i\cdot}$, $P_{\cdot\cdot i}$ for the slices with that index fixed to $i$ (for example $P_{i\cdot\cdot}(j,\ell) = P(i,j,\ell)$). For a vector $\mathbf v$, $P*_i\mathbf v$ is the $k\times k$ matrix obtained by summing over the $i$-th index with weights $\mathbf v$ (for example $(P*_1\mathbf v)(j,\ell) = \sum_m v_m P(m,j,\ell)$), so $P*_1\mathbf 1 = P_{+\cdot\cdot}$, $P*_2\mathbf 1 = P_{\cdot+\cdot}$ and $P*_3\mathbf 1 = P_{\cdot\cdot+}$ are the two-leaf marginal matrices. Write $^T$ for the transpose, $\det$ for the determinant and $\mathrm{adj}$ for the classical adjoint (the transpose of the cofactor matrix, so that $A\,\mathrm{adj}(A) = \det(A)\,I$). A principal minor of a square matrix is the determinant of its submatrix on a set of rows and the same set of columns, and it is *leading* if that set is $\{1,\dots,m\}$.

**Theorem.** For general $k$, nonsingular stochastic leaf distributions are characterized by the analogous quadratic-form conditions together with the equalities and non-vanishing conditions that identify the $GL(k,\mathbb C)^3$-orbit of $\mathrm{Diag}(\mathbf 1)$. That is, a $k\times k\times k$ tensor $P$ is the leaf distribution of GM($k$) on $T$ for some nonsingular stochastic parameters if and only if its entries are nonnegative and sum to $1$; the equalities and non-vanishing conditions identifying the orbit hold (polynomial conditions on the entries of $P$ that hold exactly when $P$ lies in the $GL(k,\mathbb C)^3$-orbit of $\mathrm{Diag}(\mathbf 1)$); $\det(P*_i\mathbf 1) \neq 0$ for $i = 1,2,3$; all leading principal minors of $\det(P_{\cdot\cdot+})\, P_{+\cdot\cdot}^T\, \mathrm{adj}(P_{\cdot\cdot+})\, P_{\cdot+\cdot}$ are positive; and all principal minors of the matrices $\det(P_{\cdot\cdot+})P_{i\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot+\cdot}$, $\det(P_{\cdot\cdot+})P_{+\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot i\cdot}$ and $\det(P_{+\cdot\cdot})P_{\cdot+\cdot}\,\mathrm{adj}(P_{+\cdot\cdot})P_{\cdot\cdot i}^T$ ($i=1,\dots,k$) are nonnegative.

## Depends on

None.

## Proof depends on

None.

## Expansion

The orbit condition only produces complex or real nonsingular parameters; recovering them explicitly, the products $P_{+\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot+\cdot}$ and their slice versions are congruent to diagonal matrices whose entries are the root weights and the Markov matrix entries, so by Sylvester's law of inertia positive definiteness (positive leading principal minors) is equivalent to positivity of the root distribution and positive semidefiniteness (nonnegative principal minors) to nonnegativity of the Markov entries.

## Sources

- Elizabeth S. Allman, John A. Rhodes, Amelia Taylor, "A semialgebraic description of the general Markov model on phylogenetic trees", arXiv:1212.1200 (2012), Section 3, Theorem thm:kstate-quadform (the $k$-state quadratic-form theorem). <https://doi.org/10.48550/arXiv.1212.1200>. Published version: SIAM Journal on Discrete Mathematics 28(2) (2014), 736–755, <https://doi.org/10.1137/120901568>; the locator above refers to the arXiv version.
