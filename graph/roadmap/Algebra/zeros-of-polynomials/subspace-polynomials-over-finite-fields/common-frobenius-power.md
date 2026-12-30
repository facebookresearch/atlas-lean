# Factoring off the common multiplicity of a linearized polynomial

Let $q$ be a prime power, let $2<k<n$, and put $F=\mathbb F_{q^n}$. Let $L(X)=\sum_{j=0}^{k}a_jX^{q^j}\in F[X]$ be nonzero, with leading coefficient $c$, and suppose its splitting field over $F$ is $F$ itself. If $V$ is its root set in $F$, then for some $t\geq 0$,

$$L(X)=c\left(\prod_{v\in V}(X-v)\right)^{q^t}.$$

Here $V$ is an $\mathbb F_q$-vector space, and $q^t$ is the ordinary power of the entire root product. The scalar outside that power is the leading coefficient of $L$.

## Depends on

- [A subspace polynomial relative to a finite field](subspace-polynomial.md), for the $q$-linearized form, not for a monicity assumption on $L$.
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Submodule](../../modules/submodule.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Subspace root polynomial](../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/subspace-root-polynomial/subspace-root-polynomial.md), for the product over the distinct elements of $V$.

## Proof depends on

- [All roots of a nonzero linearized polynomial have the same multiplicity](root-space-and-multiplicity.md), for the common multiplicity from Theorem 1 on the actual root space $V$, without assuming that its dimension is $k$.
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md), here $F$ itself.

## Related results

- [Factorization with the leading coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L299-L305 "Polynomial.Splits.eq_prod_roots")
- [Grouping linear factors by root multiplicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L828-L831 "Polynomial.prod_multiset_root_eq_finset_root")
- [A finite product of powers with the same exponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L635 "Finset.prod_pow")
- [Recovering a split polynomial from its multiset of roots](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/factorization-from-roots.md)
- [Frobenius on polynomial coefficients and exponents](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/polynomial-coefficients.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Lemma 3, p. 3, and its factorization proof, p. 4.
