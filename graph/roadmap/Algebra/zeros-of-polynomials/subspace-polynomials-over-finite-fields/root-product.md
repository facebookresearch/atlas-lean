# The monic polynomial attached to a finite-field subspace

Let $q$ be a prime power, let $2<k<n$, and let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $F=\mathbb F_{q^n}$. Set

$$P_V(X)=\prod_{v\in V}(X-v).$$

This is the unique subspace polynomial relative to $F$ whose root set is $V$. Thus for $k$-dimensional $\mathbb F_q$-subspaces $U,V$ of $F$, one has $P_U=P_V$ if and only if $U=V$. The polynomial remembers the subspace itself, not just its dimension.

## Depends on

- [A subspace polynomial relative to a finite field](subspace-polynomial.md)
- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)
- [Submodule](../../modules/submodule.md)

## Expansion

The ingredients are the linearized form of the product over a finite vector space, and recovery of a monic split polynomial from its roots with multiplicity.

## Related results

- [Recovering a split polynomial from its multiset of roots](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/factorization-from-roots.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, paragraph after Definition 1 and paragraph before Lemma 2, and Lemma 2, p. 3. The paper recalls linearization of the root product and identifies it with the unique subspace polynomial for the root set.
