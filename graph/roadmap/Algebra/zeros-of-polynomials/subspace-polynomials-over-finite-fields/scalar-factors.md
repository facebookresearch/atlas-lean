# Extracting a common scalar from the root factors

Let $q$ be a prime power and let $k,n$ be integers with $2<k<n$. Let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $F=\mathbb F_{q^n}$ and let $c\in F^\times$.

There are $q^k$ elements in $V$, and the following identity holds in $F[X]$:

$$
\prod_{v\in V}(X-cv)=c^{q^k}\prod_{v\in V}(c^{-1}X-v).
$$

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Field](../../rings-and-fields/field.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Number of functions agreeing with a given one on a set](../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md)

## Sources

- [E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, *Subspace Polynomials and Cyclic Subspace Codes*, IEEE Trans. Inform. Theory 62 (2016), 1157–1165][benSasson2016subspacev3]. In arXiv:1404.7739v3, §II, p. 2, standing range and exponent notation; proof of Lemma 5, p. 5, the two products indexed by $V$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the cardinality: [Module.card_eq_pow_finrank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finiteness.lean#L92-L95).

[benSasson2016subspacev3]: https://arxiv.org/pdf/1404.7739v3
