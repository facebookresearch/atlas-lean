# Universal symmetric matrices for Nuij pencils

Fix $d\ge1$ and real coefficients $a_1,\ldots,a_d$. For $p\in\mathbb R[z]$ of degree $d$ put

$$
p_a(z,s)=p(z)+\sum_{k=1}^d a_k s^k p^{(k)}(z).
$$

A Nuij sequence preserves real-rootedness under this operation for every such real-rooted $p$ and every real $s$. Its determinantal representation is **universal** if one real symmetric $d\times d$ matrix $A$, depending only on $a$, works for every monic real-rooted input: writing $p(z)=\prod_{i=1}^d(z-\rho_i)$ with roots counted with multiplicity and $D=\operatorname{diag}(-\rho_1,\ldots,-\rho_d)$, the identity is

$$
p_a(z,s)=\det(zI_d+D+sA).
$$

The Nuij sequences admitting such a universal matrix are exactly the vectors obtained from two real numbers $\alpha,\beta$ by the formula

$$
a_k=\frac{(\alpha-\beta)^{k-1}\bigl(\alpha+(k-1)\beta\bigr)}{k!}\qquad(1\le k\le d).
$$

For these parameters one can take $A$ with every diagonal entry equal to $\alpha$ and every off-diagonal entry equal to $\beta$. The determinant formula uses $p(z)=\det(zI_d+D)$ at $s=0$.

## Depends on

- [A single polynomial test for a Nuij sequence](single-polynomial-test.md), for the derivative pencil and the meaning of a Nuij sequence.
- [Characteristic polynomial of an operator](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md) and [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the monic polynomial in $z$ represented by the determinant.
- [Symmetric Toeplitz matrix](../../../../LinearAlgebra/special-matrices/toeplitz-block-and-offset-diagonal-means-sample-correlation/toeplitz-matrices/is-symmetric-toeplitz-matrix.md), here with the extra requirement that all off-diagonal entries share a single value, not merely that each diagonal is constant.
- Kurdyka–Paunescu, Definition 1.3 and (1.3) (v1, p. 2), with the negative-root diagonal convention of §3 (p. 6).

## Proof depends on

- Kurdyka–Paunescu, Proposition 3.2 and Lemmas 3.3–3.4 (v1, pp. 7–8): universality forces principal minors of each fixed size to agree. The constraints on the diagonal entries and the off-diagonal magnitudes and signs allow a special symmetric Toeplitz representative.
- The size-$k$ determinant in Lemma 3.5, (3.2) (v1, pp. 7–8), gives $(\alpha-\beta)^{k-1}(\alpha+(k-1)\beta)$. In the proof of Theorem B (v1, p. 9), expansion of $\det(zI_d+D+sA)$ in powers of $s$ pairs these principal minors of $A$ with $p^{(k)}(z)/k!$.
- [Hermitian matrices have real-rooted characteristic polynomials](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/charpoly-is-real-rooted.md), applied to the real symmetric matrix $-D-sA$ for real $s$, for real-rootedness of the represented polynomial.
- [A special symmetric Toeplitz representative for a universal Nuij pencil](special-toeplitz-representative.md)
- [Determinant of a special symmetric Toeplitz matrix](special-toeplitz-determinant.md)

## Expansion


The equal-principal-minor and off-diagonal magnitude lemmas support the reduction to a special symmetric Toeplitz representative, whose determinant gives the principal minor of each size. Complete the coefficient comparison in Theorem B (arXiv v1, p. 9): expand the pencil determinant in powers of $s$, match the complementary products of the root factors with $p^{(k)}(z)/k!$, and use those identities to prove the criterion with one matrix for every monic real-rooted input.

## Sources

- Krzysztof Kurdyka and Laurentiu Paunescu, *Nuij type pencils of hyperbolic polynomials*, Canadian Mathematical Bulletin **60** (2017), no. 3, 561–570. Locators for [arXiv:1504.03665v1](https://arxiv.org/abs/1504.03665v1): Definition 1.3, (1.3), Theorem B and (1.4), p. 2; monic pencils and the convention for $D$, §3, p. 6; Proposition 3.2 and Lemma 3.5, pp. 7–8; Theorem B, (3.5) and proof, p. 9.
