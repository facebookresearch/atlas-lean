# Undecidability of polynomial inequalities in densities and additive energies

For a subset $A$ of a finite abelian group $G$, write $\alpha_G(A)$ for its density and $e_G(A)$ for its **normalized** additive energy:

$$
\alpha_G(A)=\frac{|A|}{|G|},\qquad
e_G(A)=\frac{\bigl|\{(a,b,c,d)\in A^4:a+b=c+d\}\bigr|}{|G|^3}.
$$

The input is an integer $k\ge 2$ and a polynomial $q\in\mathbb Z[x_1,\ldots,x_k,y_1,\ldots,y_k]$. No algorithm decides whether

$$
q\bigl(\alpha_{G_1}(A_1),\ldots,\alpha_{G_k}(A_k),
       e_{G_1}(A_1),\ldots,e_{G_k}(A_k)\bigr)\ge 0
$$

for every choice of finite abelian groups $G_1,\ldots,G_k$ and subsets $A_i\subseteq G_i$. The pairs $(G_i,A_i)$ vary independently. Within each pair the two arguments come from the same subset, which may be empty.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of polynomial nonnegativity on reciprocals of positive integers](reciprocal-polynomial-nonnegativity-is-undecidable.md)
- [A fractional-part bound for normalized additive energy](normalized-additive-energy-fractional-part-bound.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Fermat's theorem at a local minimum](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)
- [Strict second-derivative test, maximum version](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-max-of-deriv-deriv-neg.md)

## Sources

- Yaqiao Li, “Undecidability of Polynomial Inequalities in Subset Densities and Additive Energies”, in *Computing and Combinatorics (COCOON 2025)*, Lecture Notes in Computer Science, Springer, 2025, pp. 29–40, doi:10.1007/978-981-95-0218-9_3. Read as [arXiv:2505.07378v1](https://arxiv.org/abs/2505.07378v1), §1, pp. 1–2, (1), and p. 5, Theorem 2. The energy convention is that of §3.1, p. 10, immediately before Lemma 5, as used in §3.2, pp. 11–13.
