# Cohen–Macaulay tangent cones of three-generated semigroup rings

Let $K$ be a field. Let $0<n_1<n_2<n_3$ be integers with $\gcd(n_1,n_2,n_3)=1$, and suppose they minimally generate the numerical semigroup $G=\langle n_1,n_2,n_3\rangle$: none is a nonnegative integer combination of the other two. Let $t$ be an indeterminate and put

$$
R=K[[t^{n_1},t^{n_2},t^{n_3}]]\subseteq K[[t]].
$$

Thus the exponents of a series in $R$ belong to $G$. Write $\mathfrak m=(t^{n_1},t^{n_2},t^{n_3})R$ for its maximal ideal. Fix the principal reduction $Q=(t^{n_1})R$, using the **smallest** generator.

Define the reduction number and the index of nilpotency, respectively, by

$$
r_Q(\mathfrak m)=\min\{r\in\mathbb Z_{\ge0}:\mathfrak m^{r+1}=Q\mathfrak m^r\},\qquad
s_Q(\mathfrak m)=\min\{s\in\mathbb Z_{\ge0}:\mathfrak m^{s+1}\subseteq Q\}.
$$

Here $\mathfrak m^0=R$. The tangent cone is the associated graded ring $\operatorname{gr}_{\mathfrak m}(R)=\bigoplus_{j\ge0}\mathfrak m^j/\mathfrak m^{j+1}$. Then

$$
\operatorname{gr}_{\mathfrak m}(R)\text{ is Cohen–Macaulay}
\quad\Longleftrightarrow\quad r_Q(\mathfrak m)=s_Q(\mathfrak m).
$$

## Depends on

- [Field](../../rings-and-fields/field.md) gives the coefficient field $K$.
- [Numerical semigroup](../../../NumberTheory/numerical-semigroups/basic/is-numerical-semigroup.md) gives the notion used for $G$; the condition $\gcd(n_1,n_2,n_3)=1$ makes $G$ one, since its complement in $\mathbb Z_{\ge0}$ is then finite.
- [Numerical Semigroup Multiplicity](../../../NumberTheory/numerical-semigroups/basic/numerical-semigroup-multiplicity.md) gives the least positive exponent, $n_1$ in this case.
- [Reduction of an ideal](../../../RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md) gives the equality of ideal powers used in $r_Q(\mathfrak m)$; $s_Q(\mathfrak m)$ instead uses inclusion in $Q$ itself.
- [Adic Associated Graded](../../../RingTheory/local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-associated-graded.md) gives the graded ring, and [Cohen–Macaulay local ring](../../../RingTheory/local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md) gives the depth criterion at its homogeneous maximal ideal.

## Proof depends on

- [Multiplication by the smallest generator on the tangent cone](multiplication-by-the-smallest-generator.md)
- Herzog's presentation, as recalled in Theorem 3.1 (v2, p. 7), gives the binomial relations among the three monomial generators, distinguishing the Gorenstein case from the non-Gorenstein case.
- Corollary 3.2 (v2, p. 7) supplies the presentation-specific tangent-cone criteria; in the symmetric subcase (ii), Shen instead uses the unique representation of the largest Apéry element and Remarks 2.3–2.4 (v2, p. 3) to obtain a Gorenstein tangent cone from equality of the indices, so [A Gorenstein local ring is Cohen–Macaulay](../../../RingTheory/local-rings/depth-and-regular-sequences/gorenstein-cohen-macaulay.md) applies at its homogeneous maximal ideal (proof of Theorem 3.3, v2, p. 8).

## Expansion

The factorization formulas and the forward implication work for any embedding dimension. For the converse, check the three-generator cases of Theorem 3.3 against the stated presentation criteria. Equality of the two maximum lengths does not by itself identify the two sets of exponents.

## Sources

- Yi-Huang Shen, *Communications in Algebra* **39** (2011), no. 5, [DOI 10.1080/00927872.2010.482550](https://doi.org/10.1080/00927872.2010.482550). The version read is titled [*Tangent cone of numerical semigroup rings of embedding dimension three*, arXiv:0808.2162v2](https://arxiv.org/abs/0808.2162v2). Locators in v2: semigroup ring, tangent cone and two indices, pp. 1–2; Theorem 3.1 and Corollary 3.2, p. 7; Theorem 3.3, p. 8, and its proof, pp. 8–10.
