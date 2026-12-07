# GM(2) 3-leaf model space, nonnegative parameters

This page describes which $2\times2\times2$ tensors arise as leaf distributions of the two-state general Markov model GM(2) on the 3-leaf tree from stochastic (nonnegative) parameters, by polynomial equalities and inequalities in the tensor entries, with separate cases for nonsingular and singular parameters.

**Model.** Let $T$ be the tree with leaves $1,2,3$ joined to a central root $r$. The $2$-state general Markov model GM(2) assigns a root distribution $\boldsymbol\pi = (\pi_1,\pi_2)$ and $2\times2$ matrices $M_1, M_2, M_3$ on the three edges. The parameters are *stochastic* if $\boldsymbol\pi$ has nonnegative entries summing to $1$ and each $M_e$ is a Markov matrix (nonnegative entries, rows summing to $1$). The joint distribution of the leaf states is the $2\times2\times2$ tensor

$$ P(i,j,\ell) = \sum_{m=1}^2 \pi_m\, M_1(m,i)\, M_2(m,j)\, M_3(m,\ell), \qquad \text{i.e. } P = \mathrm{Diag}(\boldsymbol\pi)\cdot(M_1,M_2,M_3), $$

where $\mathrm{Diag}(\mathbf v)$ is the diagonal tensor with entry $v_m$ at position $(m,m,m)$ and zeros elsewhere, and for a tensor $Q$ and $2\times2$ matrices $g_1,g_2,g_3$, $(Q\cdot(g_1,g_2,g_3))(i,j,\ell) = \sum_{a,b,c} Q(a,b,c)\,g_1(a,i)\,g_2(b,j)\,g_3(c,\ell)$. Parameters are *nonsingular* if every node marginal (the distribution $\boldsymbol\pi$ of the root state and the distribution $\boldsymbol\pi M_e$ of the state at leaf $e$) has no zero entry and every $M_e$ is invertible, and *singular* otherwise.

**Notation.** For a tensor $P$ write $P_{\cdot\cdot+}$, $P_{\cdot+\cdot}$, $P_{+\cdot\cdot}$ for the $2\times2$ matrices obtained by summing over the third, second, first index (for example $P_{\cdot\cdot+}(i,j) = \sum_\ell P(i,j,\ell)$), and $P_{i\cdot\cdot}$, $P_{\cdot i\cdot}$, $P_{\cdot\cdot i}$ for the slices with that index fixed to $i$ (for example $P_{i\cdot\cdot}(j,\ell) = P(i,j,\ell)$). For a vector $\mathbf v$, $P*_i\mathbf v$ is the $2\times2$ matrix obtained by summing over the $i$-th index with weights $\mathbf v$ (for example $(P*_1\mathbf v)(j,\ell) = \sum_m v_m P(m,j,\ell)$). With $\mathbf 1 = (1,1)$, the matrices $P*_1\mathbf 1 = P_{+\cdot\cdot}$, $P*_2\mathbf 1 = P_{\cdot+\cdot}$ and $P*_3\mathbf 1 = P_{\cdot\cdot+}$ are the two-leaf marginal matrices. Write $^T$ for the transpose, $\det$ for the determinant and $\mathrm{adj}$ for the classical adjoint, $\mathrm{adj}\begin{pmatrix}a&b\\c&d\end{pmatrix} = \begin{pmatrix}d&-b\\-c&a\end{pmatrix}$. A principal minor of a square matrix is the determinant of its submatrix on a set of rows and the same set of columns, and it is *leading* if that set is $\{1,\dots,m\}$. $\mathrm{Flat}_{1|23}(P)$ is the $2\times4$ flattening with rows indexed by $i$, columns indexed by $(j,\ell)$ and entries $P(i,j,\ell)$. $\mathrm{Flat}_{2|13}(P)$ and $\mathrm{Flat}_{3|12}(P)$ are defined similarly, with the second or the third index labelling the rows. Let $\Delta(P)$ be Cayley's hyperdeterminant of the $2\times2\times2$ tensor $P = (a_{ijk})$, $a_{ijk} = P(i,j,k)$:

$$ \Delta = \big(a_{111}^2a_{222}^2 + a_{112}^2a_{221}^2 + a_{121}^2a_{212}^2 + a_{122}^2a_{211}^2\big) - 2\big(a_{111}a_{112}a_{221}a_{222} + a_{111}a_{121}a_{212}a_{222} + a_{111}a_{122}a_{211}a_{222} + a_{112}a_{121}a_{212}a_{221} + a_{112}a_{122}a_{221}a_{211} + a_{121}a_{122}a_{212}a_{211}\big) + 4\big(a_{111}a_{122}a_{212}a_{221} + a_{112}a_{121}a_{211}a_{222}\big), $$

which satisfies $\Delta(P\cdot(g_1,g_2,g_3)) = \det(g_1)^2\det(g_2)^2\det(g_3)^2\,\Delta(P)$.

**Theorem.** A $2\times2\times2$ tensor $P$ is the leaf distribution of GM(2) on $T$ for some stochastic parameters if and only if its entries are nonnegative, sum to $1$, and one of the following holds.

1. *(Nonsingular case.)* $\Delta(P) > 0$; $\det(P*_i\mathbf 1) \neq 0$ for each index $i = 1,2,3$ (each two-leaf marginal matrix is invertible); all leading principal minors of

$$ \det(P_{\cdot\cdot+})\, P_{+\cdot\cdot}^T\, \mathrm{adj}(P_{\cdot\cdot+})\, P_{\cdot+\cdot} $$

   are positive; and all principal minors of the six matrices $\det(P_{\cdot\cdot+})P_{i\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot+\cdot}$, $\det(P_{\cdot\cdot+})P_{+\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot i\cdot}$ and $\det(P_{+\cdot\cdot})P_{\cdot+\cdot}\,\mathrm{adj}(P_{+\cdot\cdot})P_{\cdot\cdot i}^T$ ($i=1,2$) are nonnegative. Then $P$ arises from nonsingular parameters, unique up to swapping the two states at the root.
2. *(Singular case.)* $\Delta(P) = 0$ and all $2\times2$ minors of at least one of $\mathrm{Flat}_{1|23}(P)$, $\mathrm{Flat}_{2|13}(P)$, $\mathrm{Flat}_{3|12}(P)$ vanish. Then $P$ arises only from singular parameters, and from infinitely many of them if all entries of $P$ are positive.

## Depends on

- [Edge flattenings have rank at most the number of states](../../phylogenetic-invariants/general-markov-flattening/rank-flatten-leaf-dist-le.md)

## Proof depends on

None.

## Expansion

A complex $2\times2\times2$ tensor lies in the $GL(2,\mathbb C)^3$-orbit of $D=\mathrm{Diag}(1,1)$ iff $\Delta \neq 0$, and a real one lies in the $GL(2,\mathbb R)^3$-orbit iff $\Delta > 0$; nonsingular parameters give $P = D\cdot(\mathrm{diag}(\boldsymbol\pi)M_1, M_2, M_3)$, so $\Delta(P) > 0$. The orbit condition only produces complex or real nonsingular parameters; recovering them explicitly, the products $P_{+\cdot\cdot}^T\mathrm{adj}(P_{\cdot\cdot+})P_{\cdot+\cdot}$ and their slice versions are congruent to diagonal matrices whose entries are the root weights and the Markov matrix entries, so by Sylvester's law of inertia positive definiteness (positive leading principal minors) is equivalent to positivity of the root distribution and positive semidefiniteness (nonnegative principal minors) to nonnegativity of the Markov entries. In the singular case the orbit classification of $2\times2\times2$ real tensors leaves only the orbit of $\mathrm{Diag}(1,0)$ (tensor rank $1$) and the orbits of tensors with one zero slice (multilinear rank $(2,2,1)$), each of which is realized by explicit families of singular stochastic parameters. The 3-leaf descriptions are the building blocks for the $n$-leaf case, glued through flattening rank conditions on edges.

## Sources

- Elizabeth S. Allman, John A. Rhodes, Amelia Taylor, "A semialgebraic description of the general Markov model on phylogenetic trees", arXiv:1212.1200 (2012), Section 3, Theorem thm:nonneg (GM(2) on the 3-leaf tree, nonnegative parameters). <https://doi.org/10.48550/arXiv.1212.1200>. Published version: SIAM Journal on Discrete Mathematics 28(2) (2014), 736–755, <https://doi.org/10.1137/120901568>; the locator above refers to the arXiv version.
