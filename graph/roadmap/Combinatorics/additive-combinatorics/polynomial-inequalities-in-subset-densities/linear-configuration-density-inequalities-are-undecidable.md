# Undecidability of linear inequalities in configuration densities

Let $A$ be a subset of a finite abelian group $G$, written additively. A linear form in $k$ variables has the form $f(g)=\sum_{j=1}^k c_j g_j$ with $c_j\in\mathbb Z$. A system $L$ specifies finitely many tests on a common tuple $g=(g_1,\ldots,g_k)\in G^k$. A form $f$ tests whether $f(g)\in A$; a negated form $\neg f$ tests whether $f(g)\notin A$. The configuration density of $L$ is

$$
t(L,A)=\Pr_{g\text{ uniform in }G^k}[\text{all tests in }L\text{ pass}].
$$

A *quantum system* is a formal product of systems. Its density is the product of their densities: $t(L\cdot L',A)=t(L,A)t(L',A)$.

The input consists of positive integers $m,k$, quantum systems $L_1,\ldots,L_m$ in $k$ variables and coefficients $a_1,\ldots,a_m\in\mathbb Z$. No algorithm decides whether

$$
\sum_{i=1}^m a_i\,t(L_i,A)\ge 0
$$

holds for every finite abelian group $G$ and every $A\subseteq G$. All terms refer to the same subset of the same group.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of polynomial nonnegativity on the reciprocal grid](../../../GraphTheory/extremal-graph-theory/triangle-density-and-flag-algebras/homomorphism-density-inequalities/reciprocal-grid-nonnegativity.md)
- [Bollobás's piecewise-linear bound for triangle density](../../../GraphTheory/extremal-graph-theory/triangle-density-and-flag-algebras/homomorphism-density-inequalities/bollobas-triangle-density-bound.md)
- [A penalty polynomial for the edge–triangle region](../../../GraphTheory/extremal-graph-theory/triangle-density-and-flag-algebras/homomorphism-density-inequalities/edge-triangle-penalty-polynomial.md)

## Sources

- Yaqiao Li, “Undecidability of Polynomial Inequalities in Subset Densities and Additive Energies”, in *Computing and Combinatorics (COCOON 2025)*, Lecture Notes in Computer Science, Springer, 2025, pp. 29–40, doi:10.1007/978-981-95-0218-9_3. Read as [arXiv:2505.07378v1](https://arxiv.org/abs/2505.07378v1), §1, p. 4, (6) and Theorem 1; §2.1, pp. 5–6, Lemma 3 and the negation convention following (9).
