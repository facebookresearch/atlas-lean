# The adjugate of a Dickson matrix is a Dickson matrix

**Theorem (Wu–Liu, Theorem 4.12).** Let $q$ be a prime power, let $n\ge 1$, and put $E=\mathbb F_{q^n}$. A matrix over $E$ is Dickson if its $(i,j)$ entry has the form $a_{(j-i)\bmod n}^{q^i}$ for some $a_0,\ldots,a_{n-1}\in E$ and all $0\le i,j<n$. If $D$ is a Dickson matrix, then $\operatorname{adj}(D)$, the transpose of its signed cofactor matrix, is also a Dickson matrix. No invertibility assumption is needed.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the coefficient field.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §4 for Frobenius.

## Proof depends on

- Wu–Liu, Lemma 4.6 (p. 13), factors a Dickson matrix using matrices of Frobenius powers. Lemma 4.8 and Corollary 4.9 (pp. 13–14) describe the adjugates of those factors and the basis property of their cofactors.
- Wu–Liu, Lemma 4.10 (pp. 14–15), shows that the diagonal sign matrix from Lemma 4.8 preserves Dickson form when applied on both sides. Lemma 4.11 (p. 15) gives the adjugate identities for transposes and products.

## Sources

- Baofeng Wu and Zhuojun Liu, [*Linearized polynomials over finite fields revisited*](https://doi.org/10.1016/j.ffa.2013.03.003), *Finite Fields and Their Applications* **22** (2013), 79–100. [arXiv:1211.5475v1](https://arxiv.org/pdf/1211.5475v1), §4, p. 9 for Dickson form and Theorem 4.12, p. 15, for closure under adjugation.
