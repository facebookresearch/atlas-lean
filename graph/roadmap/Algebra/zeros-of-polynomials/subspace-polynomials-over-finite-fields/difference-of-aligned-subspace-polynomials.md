# Difference of the aligned subspace polynomials

Let $q$ be a prime power, $n$ a positive integer and $F=\mathbb F_{q^n}$. Let $V,U$ be distinct $\mathbb F_q$-subspaces of $F$ of dimensions $k_1,k_2$, respectively, with $2<k_1\le k_2<n$. Write $P_W(X)=\prod_{w\in W}(X-w)$ for $W=V,U$. For $h=k_2-k_1$, define the comparison polynomial in $F[X]$ by

$$
Q(X)=P_U(X)-P_V(X)^{q^h}.
$$

The power is taken in $F[X]$, not by composing polynomial maps.

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), arXiv:1404.7739v3, §II, standing convention, p. 2; proof of Lemma 4, definition of $Q$, p. 4.
- Journal edition: [*IEEE Transactions on Information Theory* **62** (2016), no. 3, 1157–1165](https://doi.org/10.1109/TIT.2016.2520479) (not read; unverified).
