# Degree after cancellation of the leading powers

Let $q$ be a prime power, $n$ a positive integer and $F=\mathbb F_{q^n}$. Let $V,U$ be distinct $\mathbb F_q$-subspaces of $F$ of dimensions $k_1,k_2$, respectively, with $2<k_1\le k_2<n$. Write $P_W(X)=\prod_{w\in W}(X-w)$ for $W=V,U$. Suppose

$$
P_V(X)=X^{q^{k_1}}+\sum_{j=0}^{t}a_jX^{q^j},\qquad
P_U(X)=X^{q^{k_2}}+\sum_{j=0}^{s}b_jX^{q^j},
$$

where $0\le t<k_1$ and $0\le s<k_2$ are integers, the coefficients lie in $F$, and $a_t,b_s$ are nonzero. Set $h=k_2-k_1$ and $Q=P_U-P_V^{q^h}$, using an ordinary polynomial power. Then

$$
\deg Q\le\max\{q^s,q^{t+h}\}.
$$

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Difference of the aligned subspace polynomials](difference-of-aligned-subspace-polynomials.md)

## Proof depends on

- [Aligning the leading powers of two subspace polynomials](aligning-the-leading-frobenius-powers.md)
- [Uniform degree bound for a finite sum of polynomials](natural-degree-of-a-finite-sum.md)
- [Degree bound for a difference of polynomials](natural-degree-of-a-difference.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), arXiv:1404.7739v3, §II, standing convention, p. 2; proof of Lemma 4, bound on the degree of $Q$, p. 4.
- Journal edition: [*IEEE Transactions on Information Theory* **62** (2016), no. 3, 1157–1165](https://doi.org/10.1109/TIT.2016.2520479) (not read; unverified).
