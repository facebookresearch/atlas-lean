# How scaling a subspace changes its root polynomial

Let $q$ be a prime power, let $2<k<n$, and let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $F=\mathbb F_{q^n}$. For $c\in F^\times$ let $cV=\{cv:v\in V\}$. Then

$$P_{cV}(X)=c^{q^k}P_V(c^{-1}X).$$

In particular if $a_j$ is the coefficient of $X^{q^j}$ in $P_V$, the corresponding coefficient in $P_{cV}$ is $c^{q^k-q^j}a_j$. The exponent in the outside factor is $q^k$, the number of elements of $V$.

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Field](../../rings-and-fields/field.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Number of functions agreeing with a given one on a set](../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md), with no coordinates prescribed: $d$ basis coordinates in $\mathbb F_q$ give $q^d$ vectors.

## Expansion

Reindex the factors by the scalar bijection on the space and use the cardinality $q^k$ to count the scalar factors.

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Lemma 5, p. 5, including the coefficient formula and the proof by the product over the scaled subspace.
