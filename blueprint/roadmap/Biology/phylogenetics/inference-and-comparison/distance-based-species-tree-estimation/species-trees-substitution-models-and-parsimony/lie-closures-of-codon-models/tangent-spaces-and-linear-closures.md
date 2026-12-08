# Tangent spaces and linear closures

This page compares two linear spaces attached to a set of matrices cut out by polynomial equations in its entries: the tangent space of the set at one of its points, and the smallest linear space that contains the set.

**Setting.** Let $\mathrm{Mat}_{n\times m}(\mathbb R)$ be the set of real $n\times m$ matrices, a linear space under matrix addition, and let $\mathcal A\subseteq\mathrm{Mat}_{n\times m}(\mathbb R)$ be a set defined by polynomial constraints on its entries. The constraints have positive degree when every term of every constraint polynomial has degree $1$ or more. A constraint is homogeneous when all its terms have the same degree.

- The **linear closure** of $\mathcal A$ is the smallest linear subspace of $\mathrm{Mat}_{n\times m}(\mathbb R)$ containing $\mathcal A$.
- For $B\in\mathcal A$, the **tangent space** of $\mathcal A$ at $B$ is $T_B(\mathcal A)=\operatorname{span}_{\mathbb R}\{A'(0): A(t)\in\mathcal A\ \forall t,\ A(0)=B\}$, the span of the derivatives at $0$ of smooth paths $A(t)$ in $\mathcal A$ that start at $B$. Here $0$ is the zero matrix.

**Lemma.** If $\mathcal A$ is defined by polynomial constraints of positive degree, then (i) $T_B(\mathcal A)$ is a subspace of the linear closure of $\mathcal A$ for every $B\in\mathcal A$; (ii) if all constraints are homogeneous of positive degree, $T_0(\mathcal A)$ equals the linear closure.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) of the lemma holds because derivatives of paths in $\mathcal A$ are limits of difference quotients, which lie in any linear space containing $\mathcal A$, and linear spaces are closed. For (ii), homogeneity makes $t\mapsto tC$ a path in $\mathcal A$ through $0$ for every $C\in\mathcal A$, so $C\in T_0(\mathcal A)$.

## Sources

- Julia A. Shore, Jeremy G. Sumner, Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", Journal of Mathematical Biology 81 (2020), 549–573, <https://doi.org/10.1007/s00285-020-01519-5>. Published version of arXiv:1804.11249, cited next; locators there refer to the arXiv version.
- Julia A. Shore, Jeremy G. Sumner and Barbara R. Holland, "The impracticalities of multiplicatively-closed codon models: a retreat to linear alternatives", arXiv (2018): Section 3, lemma on tangent spaces and linear closures. <https://doi.org/10.48550/arXiv.1804.11249>
