# Intersection dimension from coefficient gaps in equal dimension

Let $q$ be a prime power and let $k,n$ be integers with $2<k<n$. Let $U$ and $V$ be distinct $k$-dimensional $\mathbb F_q$-subspaces of $\mathbb F_{q^n}$. For each $W\in\{U,V\}$ let $i_W$ be the largest index $j<k$ for which $X^{q^j}$ has nonzero coefficient in $P_W(X)=\prod_{w\in W}(X-w)$, with $j$ a nonnegative integer. Set $\operatorname{gap}(W)=k-i_W$. Then

$$
\dim_{\mathbb F_q}(U\cap V)\le k-\min\{\operatorname{gap}(U),\operatorname{gap}(V)\}.
$$

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [The gap between the two highest nonzero Frobenius exponents](coefficient-gap.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [Linearized form over a finite base field](../../../Combinatorics/not-yet-classified/subspace-root-polynomial/subspace-root-polynomial-linearized.md)
- [Intersection dimension from the two exponent indices](intersection-dimension-from-exponent-indices.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), arXiv:1404.7739v3, §II, standing convention, p. 2; Definition 3, Lemma 4 and the equal-dimension specialization introducing Corollary 1, p. 4. Distinctness is retained from Lemma 4.
- Journal edition: [*IEEE Transactions on Information Theory* **62** (2016), no. 3, 1157–1165](https://doi.org/10.1109/TIT.2016.2520479) (not read; unverified).
