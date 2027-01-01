# An irreducible characteristic polynomial is determined by annihilation

**Lemma (Peruginelli, §6, paragraph following Corollary 6.1).** Let $D$ be an integral domain with fraction field $K$, let $n\ge 1$, and let $p\in D[X]$ be monic of degree $n$ and irreducible in $K[X]$. Write $M_n(D)$ for the ring of $n\times n$ matrices over $D$ and $M_n^p(D)$ for the matrices in that ring with characteristic polynomial $p$. Then

$$
M_n^p(D)=\{M\in M_n(D):p(M)=0\}.
$$

## Depends on

- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)

## Proof depends on

- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)

## Proof

Cayley–Hamilton gives $p(M)=0$ whenever $M$ has characteristic polynomial $p$. Conversely, if $p(M)=0$, the minimal polynomial of $M$ over $K$ is a nonconstant monic divisor of $p$, so it equals $p$ by irreducibility. Over $K$ the characteristic and minimal polynomials have the same irreducible factors. Since the characteristic polynomial is monic of degree $n=\deg p$, it too equals $p$. The determinant defining the characteristic polynomial over $D$ has the same coefficients after inclusion into $K$, so the equality holds over $D$.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §2, proof of Lemma 2.1, and §6, proof of Corollary 6.1 and the paragraph immediately following it ([arXiv:1301.6332v3](https://arxiv.org/pdf/1301.6332), pp. 3 and 11, respectively).
