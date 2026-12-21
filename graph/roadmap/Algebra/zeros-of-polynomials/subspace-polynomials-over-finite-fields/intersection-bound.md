# Coefficients bound the intersection of two distinct root spaces

Let $q$ be a prime power and $F=\mathbb F_{q^n}$. Let $V,U\subseteq F$ be **distinct** $\mathbb F_q$-subspaces with dimensions $2<k_1\leq k_2<n$, respectively. Suppose their subspace polynomials have the forms

$$P_V(X)=X^{q^{k_1}}+\sum_{j=0}^{t} a_jX^{q^j},\qquad P_U(X)=X^{q^{k_2}}+\sum_{j=0}^{s} b_jX^{q^j},$$

where $t<k_1$, $s<k_2$, $a_t\ne0$, and $b_s\ne0$. Then

$$\dim_{\mathbb F_q}(U\cap V)\leq\max\{s,\ t+k_2-k_1\}.$$

When $k_1=k_2=k$, the bound is $k-\min\{\mathrm{gap}(U),\mathrm{gap}(V)\}$, still for **distinct** subspaces.

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [The gap between the two highest nonzero Frobenius exponents](coefficient-gap.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md), for the bijection sending a vector to its coordinates in a basis.
- [Number of functions agreeing with a given one on a set](../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md), with no coordinates prescribed: $d$ basis coordinates in $\mathbb F_q$ give $q^d$ vectors.

## Expansion

The proof compares the simple common roots using a polynomial gcd. Subtracting the appropriate ordinary Frobenius power cancels the leading term. Converting the remaining degree bound into a dimension bound uses the cardinality of a finite vector space.

## Related results

- [Testing divisibility by a split polynomial with root multiplicities](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/divisibility.md)
- [Frobenius on polynomial coefficients and exponents](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/polynomial-coefficients.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Lemma 4, its proof and its equal-dimension specialization in Corollary 1, p. 4; the distinctness hypothesis is inherited from the lemma.
