# Multiplication by a nonzero field element on a subspace

Let $q$ be a prime power and let $k,n$ be integers with $2<k<n$. Let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $F=\mathbb F_{q^n}$ and let $c\in F^\times$.

The set $cV=\{cv:v\in V\}$ is a $k$-dimensional $\mathbb F_q$-subspace of $F$. The map

$$
V\longrightarrow cV,\qquad v\longmapsto cv
$$

is an $\mathbb F_q$-linear bijection, with inverse $u\mapsto c^{-1}u$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Field](../../rings-and-fields/field.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)
- [Semilinear equivalences — definition](../../modules/semilinear-equivalences/statement.md)

## Proof depends on

- [Linear map](../../modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../modules/range-linear-map.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Sources

- [E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, *Subspace Polynomials and Cyclic Subspace Codes*, IEEE Trans. Inform. Theory 62 (2016), 1157–1165][benSasson2016subspacev3]. In arXiv:1404.7739v3, §I, p. 1, cyclic shifts and their dimension; §II, p. 2, standing range, and proof of Lemma 5, p. 5, the indexing bijection.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the linear equivalence and its inverse: [Units.mulLeftLinearEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Equiv/Basic.lean#L922-L943) and [LinearEquiv.submoduleMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Map.lean#L761-L794).

[benSasson2016subspacev3]: https://arxiv.org/pdf/1404.7739v3
