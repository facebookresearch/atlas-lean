# Linear versions at the all-ones matrix

This page describes how the constraints of a set of matrices defined by polynomial equations turn into linear constraints on its linear version, when the tangent space is taken at the matrix whose entries are all equal to 1.

**Setting.** Let $\mathrm{Mat}_{n\times m}(\mathbb R)$ be the set of real $n\times m$ matrices. Let $\mathcal X$ be a set of polynomials, each of degree at least $1$, in the entries $c_{ij}$ of a matrix $C\in\mathrm{Mat}_{n\times m}(\mathbb R)$. The set defined by these polynomial constraints is $\mathcal A=\{C\in\mathrm{Mat}_{n\times m}(\mathbb R): f(C)=0\ \text{for all}\ f\in\mathcal X\}$. For $B\in\mathcal A$, the tangent space $T_B(\mathcal A)=\operatorname{span}_{\mathbb R}\{A'(0): A(t)\in\mathcal A\ \forall t,\ A(0)=B\}$, taken over smooth paths $A(t)$ in $\mathcal A$, is the **linear version** of $\mathcal A$ at $B$. Let $J$ be the $n\times m$ matrix with all entries equal to $1$, and assume that $J\in\mathcal A$.

**Rewritten constraints.** Write each $f\in\mathcal X$ as $f=a_0+\sum_l a_l\prod_{i,j}c_{ij}^{k_{ij;l}}$, with real coefficients $a_0,a_l$, constant term $a_0$, and exponents $k_{ij;l}\in\{0,1,2,\dots\}$. Replacing every product by a sum and every nonzero constant by $0$ gives the linear polynomial $f^{\mathrm{lin}}=\sum_l a_l\sum_{i,j}k_{ij;l}\,c_{ij}$. Here a power $c_{ij}^{k}$ is a product of $k$ copies of $c_{ij}$, so it becomes $k\,c_{ij}$. For example, $c_{11}c_{22}-c_{12}$ becomes $c_{11}+c_{22}-c_{12}$.

**Lemma.** At $B$ with all entries equal to $1$, the linear version replaces every product in a constraint by a sum and every nonzero constant by $0$, in this sense: every matrix $C\in T_J(\mathcal A)$ satisfies $f^{\mathrm{lin}}(C)=0$ for every $f\in\mathcal X$, so $T_J(\mathcal A)$ is contained in the linear space of matrices that satisfy all the rewritten constraints.

## Depends on

None.

## Proof depends on

None.

## Sources

- Julia A. Shore, Jeremy G. Sumner, Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", Journal of Mathematical Biology 81 (2020), 549–573, <https://doi.org/10.1007/s00285-020-01519-5>. Published version of arXiv:1804.11249, cited next; locators there refer to the arXiv version.
- Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", arXiv (2018): Section 3 (definitions of tangent space and linear version; lemma on linear versions at the all-ones matrix). <https://doi.org/10.48550/arXiv.1804.11249>
