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

One input still needs to be supplied: for a finite $\mathbb F_q$-subspace $V$, the product over $V$ has only powers $X^{q^j}$. The uniqueness step then uses the factorization of a monic polynomial with the prescribed simple roots.

## Related results

- [Recovering a split polynomial from its multiset of roots](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/factorization-from-roots.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; locators in arXiv:1404.7739v3, §II, paragraphs after Definition 1 and before Lemma 2, and Lemma 2, p. 3. Before Lemma 2 the authors use the linearized form of the root product, which they attribute to MacWilliams and Sloane; Lemma 2 identifies a subspace by its polynomial.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, p. 118, as cited in Ben-Sasson–Etzion–Gabizon–Raviv, arXiv:1404.7739v3, §II, p. 3. (not read; unverified)
