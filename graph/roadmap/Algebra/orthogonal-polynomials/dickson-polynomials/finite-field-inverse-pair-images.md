# A finite field as two inverse-pair images

**Lemma (Bluher, §2, Lemma 2.1, p. 5).** Let $q$ be a prime power and view $\mathbb F_q$ inside its algebraic closure $\overline{\mathbb F}_q$. For $d\in\{q-1,q+1\}$, set $H_d=\{u+u^{-1}:u\in\overline{\mathbb F}_q^\times,\ u^d=1\}$. Then

$$
\mathbb F_q=H_{q-1}\cup H_{q+1},\qquad H_{q-1}\cap H_{q+1}=\{2,-2\}.
$$

In characteristic two, the intersection is the singleton $\{0\}$.

**Proof.** Every $a\in\overline{\mathbb F}_q$ is $u+u^{-1}$ for a root $u$ of $X^2-aX+1$; the constant term ensures $u\ne0$. For nonzero $u,v$, equality of their inverse-pair sums is equivalent to $(uv-1)(u-v)=0$, by clearing denominators. Thus $a^q=a$ exactly when $u^q$ is either $u$ or $u^{-1}$. These two cases are equivalent to $u^{q-1}=1$ or $u^{q+1}=1$, respectively, proving the union. If a sum belongs to both pieces, its two representatives are equal or inverse, so either representative satisfies both root-of-unity equations. Their common roots have order dividing $\gcd(q-1,q+1)$, which is $2$ for odd $q$ and $1$ for even $q$. Taking the inverse-pair sums of these roots gives the stated intersection.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §2, equations (9)–(11) and Lemma 2.1, p. 5. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
