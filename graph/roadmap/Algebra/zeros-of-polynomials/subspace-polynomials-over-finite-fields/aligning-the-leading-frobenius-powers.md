# Aligning the leading powers of two subspace polynomials

Let $q$ be a prime power, $n$ a positive integer and $F=\mathbb F_{q^n}$. Let $V,U$ be distinct $\mathbb F_q$-subspaces of $F$ of dimensions $k_1,k_2$, respectively, with $2<k_1\le k_2<n$. Write $P_W(X)=\prod_{w\in W}(X-w)$ for $W=V,U$. Suppose

$$
P_V(X)=X^{q^{k_1}}+\sum_{j=0}^{t}a_jX^{q^j},\qquad
P_U(X)=X^{q^{k_2}}+\sum_{j=0}^{s}b_jX^{q^j},
$$

where $0\le t<k_1$ and $0\le s<k_2$ are integers, the coefficients lie in $F$, and $a_t,b_s$ are nonzero. Set $h=k_2-k_1$. The ordinary $q^h$-th power of the entire polynomial $P_V$ satisfies

$$
P_V(X)^{q^h}=X^{q^{k_2}}+\sum_{j=0}^t a_j^{q^h}X^{q^{j+h}}.
$$

For $h=0$ the exponent $q^h$ is one.

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [Taking a Frobenius power term by term in a finite sum](../../rings-and-fields/frobenius-endomorphism-basics/finite-sums.md), using the characteristic prime and its iterates.

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), arXiv:1404.7739v3, §II, standing convention, p. 2; proof of Lemma 4, first display of the powered polynomial, p. 4.
- Journal edition: [*IEEE Transactions on Information Theory* **62** (2016), no. 3, 1157–1165](https://doi.org/10.1109/TIT.2016.2520479) (not read; unverified).
