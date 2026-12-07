# GM(2) 3-leaf model space, positive parameters

This page describes which $2\times2\times2$ tensors arise as leaf distributions of the two-state general Markov model GM(2) on the 3-leaf tree from strictly positive stochastic parameters, by polynomial equalities and inequalities in the tensor entries.

**Model.** Let $T$ be the tree with leaves $1,2,3$ joined to a central root $r$. The $2$-state general Markov model GM(2) assigns a root distribution $\boldsymbol\pi = (\pi_1,\pi_2)$ with nonnegative entries summing to $1$ and $2\times2$ Markov matrices $M_1, M_2, M_3$ on the three edges (nonnegative entries, rows summing to $1$). The parameters are *strictly positive* if all entries of $\boldsymbol\pi$ and of every $M_e$ are positive. The joint distribution of the leaf states is the $2\times2\times2$ tensor

$$ P(i,j,\ell) = \sum_{m=1}^2 \pi_m\, M_1(m,i)\, M_2(m,j)\, M_3(m,\ell), \qquad \text{i.e. } P = \mathrm{Diag}(\boldsymbol\pi)\cdot(M_1,M_2,M_3), $$

where $\mathrm{Diag}(\mathbf v)$ is the diagonal tensor with entry $v_m$ at position $(m,m,m)$ and zeros elsewhere, and for a tensor $Q$ and $2\times2$ matrices $g_1,g_2,g_3$, $(Q\cdot(g_1,g_2,g_3))(i,j,\ell) = \sum_{a,b,c} Q(a,b,c)\,g_1(a,i)\,g_2(b,j)\,g_3(c,\ell)$.

**Notation.** For a tensor $P$ write $P_{\cdot\cdot+}$, $P_{\cdot+\cdot}$, $P_{+\cdot\cdot}$ for the $2\times2$ matrices obtained by summing over the third, second, first index (for example $P_{\cdot\cdot+}(i,j) = \sum_\ell P(i,j,\ell)$), and $P_{i\cdot\cdot}$, $P_{\cdot i\cdot}$, $P_{\cdot\cdot i}$ for the slices with that index fixed to $i$ (for example $P_{i\cdot\cdot}(j,\ell) = P(i,j,\ell)$). For a vector $\mathbf v$, $P*_i\mathbf v$ is the $2\times2$ matrix obtained by summing over the $i$-th index with weights $\mathbf v$ (for example $(P*_1\mathbf v)(j,\ell) = \sum_m v_m P(m,j,\ell)$). With $\mathbf 1 = (1,1)$, the matrices $P*_1\mathbf 1 = P_{+\cdot\cdot}$, $P*_2\mathbf 1 = P_{\cdot+\cdot}$ and $P*_3\mathbf 1 = P_{\cdot\cdot+}$ are the two-leaf marginal matrices. Write $^T$ for the transpose, $\det$ for the determinant and $\mathrm{adj}$ for the classical adjoint, $\mathrm{adj}\begin{pmatrix}a&b\\c&d\end{pmatrix} = \begin{pmatrix}d&-b\\-c&a\end{pmatrix}$. A principal minor of a square matrix is the determinant of its submatrix on a set of rows and the same set of columns, and it is *leading* if that set is $\{1,\dots,m\}$. $\mathrm{Flat}_{1|23}(P)$ is the $2\times4$ flattening with rows indexed by $i$, columns indexed by $(j,\ell)$ and entries $P(i,j,\ell)$. $\mathrm{Flat}_{2|13}(P)$ and $\mathrm{Flat}_{3|12}(P)$ are defined similarly, with the second or the third index labelling the rows. Let $\Delta(P)$ be Cayley's hyperdeterminant of the $2\times2\times2$ tensor $P = (a_{ijk})$, $a_{ijk} = P(i,j,k)$:

$$ \Delta = \big(a_{111}^2a_{222}^2 + a_{112}^2a_{221}^2 + a_{121}^2a_{212}^2 + a_{122}^2a_{211}^2\big) - 2\big(a_{111}a_{112}a_{221}a_{222} + a_{111}a_{121}a_{212}a_{222} + a_{111}a_{122}a_{211}a_{222} + a_{112}a_{121}a_{212}a_{221} + a_{112}a_{122}a_{221}a_{211} + a_{121}a_{122}a_{212}a_{211}\big) + 4\big(a_{111}a_{122}a_{212}a_{221} + a_{112}a_{121}a_{211}a_{222}\big). $$

Below, "the same statement" is the theorem of [GM(2) 3-leaf model space, nonnegative parameters](gm-2-3-leaf-model-space-nonnegative-parameters.md) for stochastic parameters, and "case 1" is its nonsingular case.

**Theorem.** For strictly positive parameters the same statement holds with positive entries of $P$ and with "nonnegative principal minors" in case 1 replaced by "positive leading principal minors". That is, a $2\times2\times2$ tensor $P$ is the leaf distribution of GM(2) on $T$ for some strictly positive stochastic parameters if and only if its entries are positive, sum to $1$, and one of the following holds.

1. $\Delta(P) > 0$; $\det(P*_i\mathbf 1) \neq 0$ for each index $i = 1,2,3$; all leading principal minors of

$$ \det(P_{\cdot\cdot+})\, P_{+\cdot\cdot}^T\, \mathrm{adj}(P_{\cdot\cdot+})\, P_{\cdot+\cdot} $$

   are positive; and all leading principal minors of the six matrices $\det(P_{\cdot\cdot+})P_{i\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot+\cdot}$, $\det(P_{\cdot\cdot+})P_{+\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot i\cdot}$ and $\det(P_{+\cdot\cdot})P_{\cdot+\cdot}\,\mathrm{adj}(P_{+\cdot\cdot})P_{\cdot\cdot i}^T$ ($i=1,2$) are positive.
2. $\Delta(P) = 0$ and all $2\times2$ minors of at least one of $\mathrm{Flat}_{1|23}(P)$, $\mathrm{Flat}_{2|13}(P)$, $\mathrm{Flat}_{3|12}(P)$ vanish.

## Depends on

- [GM(2) 3-leaf model space, nonnegative parameters](gm-2-3-leaf-model-space-nonnegative-parameters.md)
- [Edge flattenings have rank at most the number of states](../../phylogenetic-invariants/general-markov-flattening/rank-flatten-leaf-dist-le.md)

## Proof depends on

None.

## Expansion

Recovering the parameters explicitly, the products $P_{+\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot+\cdot}$ and their slice versions are congruent to diagonal matrices whose entries are the root weights and the Markov matrix entries, so by Sylvester's law of inertia positive definiteness (positive leading principal minors) is equivalent to positivity of the root distribution.

## Sources

- Elizabeth S. Allman, John A. Rhodes, Amelia Taylor, "A semialgebraic description of the general Markov model on phylogenetic trees", arXiv:1212.1200 (2012), Section 3, Theorem thm:pos (GM(2) on the 3-leaf tree, positive parameters). <https://doi.org/10.48550/arXiv.1212.1200>. Published version: SIAM Journal on Discrete Mathematics 28(2) (2014), 736–755, <https://doi.org/10.1137/120901568>; the locator above refers to the arXiv version.
