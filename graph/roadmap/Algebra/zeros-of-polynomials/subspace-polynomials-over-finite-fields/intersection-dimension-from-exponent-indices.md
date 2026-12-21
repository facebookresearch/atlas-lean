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

- [Linearized form over a finite base field](../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/subspace-root-polynomial/subspace-root-polynomial-linearized.md)
- [Exact roots of the subspace product](../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/subspace-root-polynomial/subspace-root-polynomial-eval-zero.md)
- [Taking a Frobenius power term by term in a finite sum](../../rings-and-fields/frobenius-endomorphism-basics/finite-sums.md), using the characteristic prime and its iterates.
- [The Euclidean algorithm for a pair of elements](../../../RingTheory/factorization-domains/euclidean-domains/euclidean-algorithm.md)
- [Roots of the Euclidean gcd of two polynomials](common-roots-of-the-euclidean-gcd.md)
- [Squarefree divisors of positive powers](squarefree-divisors-of-powers.md)
- [Uniform degree bound for a finite sum of polynomials](natural-degree-of-a-finite-sum.md)
- [Degree bound for a difference of polynomials](natural-degree-of-a-difference.md)
- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md), for the bijection sending a vector to its coordinates in a basis.
- [Number of functions agreeing with a given one on a set](../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md), with no coordinates prescribed: $d$ basis coordinates in $\mathbb F_q$ give $q^d$ vectors.

## Expansion

Separate the steps in §II, Lemma 4, p. 4 of the preprint:

- Align the leading terms using the ordinary power $P_V^{q^{k_2-k_1}}$, distinguishing this operation from a shift of the root subspace.
- Compare the monic greatest common divisors before and after taking that power. Track simplicity of the roots of $P_U$ and identify the common roots.
- Form the difference with $P_U$. Use distinctness to address nonvanishing, then bound the remaining degree after leading-term cancellation.
- Convert a count of distinct roots to a dimension bound, including the case of a zero-dimensional intersection. Treat the gap expression in Corollary 1 as the equal-dimension case for distinct subspaces.

## Related results

- [Testing divisibility by a split polynomial with root multiplicities](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/divisibility.md)
- [Frobenius on polynomial coefficients and exponents](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/polynomial-coefficients.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), arXiv:1404.7739v3, §II, standing convention, p. 2; Definition 3, Lemma 4 and its proof, and Corollary 1 as the equal-dimension case, p. 4.
- Journal edition: [*IEEE Transactions on Information Theory* **62** (2016), no. 3, 1157–1165](https://doi.org/10.1109/TIT.2016.2520479) (not read; unverified).
