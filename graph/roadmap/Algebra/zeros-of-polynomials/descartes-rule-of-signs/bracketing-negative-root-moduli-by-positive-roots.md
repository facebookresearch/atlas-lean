# The two positive roots bracket the moduli of the negative roots

Let $P(X)=X^d+a_{d-1}X^{d-1}+\cdots+a_1X+a_0$ be a real polynomial with all roots real, where $d\ge 4$. Assume $a_0>0$ and $a_j<0$ for every $1\le j\le d-1$. Thus $P$ is monic and its coefficient signs, from leading to constant, are $+$, then $d-1$ minus signs, then $+$.

List roots with their multiplicities. Write $\beta\le\alpha$ for the two positive roots and $-\gamma_1,\ldots,-\gamma_{d-2}$ for the negative roots, indexed by increasing modulus. Then

$$
0<\beta<\gamma_1\le\cdots\le\gamma_{d-2}<\alpha.
$$

Both comparisons with the positive roots are strict; the negative roots need not have distinct moduli. In Kostov's Notation 1, the sign pattern is $\Sigma_{1,d-1,1}$ and its root counts by modulus are $(m^*,n^*,q^*)=(0,d-2,0)$: all $d-2$ negative-root moduli lie in the open interval $(\beta,\alpha)$.

## Depends on

- [Real-rooted polynomials](../real-rooted-polynomials/is-real-rooted.md), for the condition that every root is real.
- [Number of sign changes of a sign pattern](sign-changes.md), for the signs of the nonzero coefficients and the changes between consecutive signs.
- [Descartes' rule of signs with parity](exists-sign-variations-eq-roots-count-p.md), applied to $P(X)$ and $P(-X)$ for the positive and negative root counts in Kostov's setting (v1, §1, pp. 1–2).

## Proof depends on

- [Coefficients of a product of affine linear polynomials](../../polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md), applied to the factors $X-r_i$ (indexed by position, so repeated roots stay repeated) at degrees $d-1$ and $1$: this gives $a_{d-1}=-\sum_i r_i$ and, since $a_0>0$ rules out a zero root, $a_1=-a_0\sum_i 1/r_i$. Kostov uses the coefficients of $X^{d-1}$ and $X$ to compare sums of root moduli and sums of their reciprocals in (4.1) (v1, p. 8).
- Kostov's proof of Theorem 2 (v1, pp. 8–9) uses both inequalities of (4.1). In degree four it separately rules out the ordering $\gamma_1\le\beta\le\alpha\le\gamma_2$.

## Expansion

Formalize the strict bounds on the negative-root moduli in Kostov's Theorem 2, including the quartic case.

## Sources

- Vladimir Petrov Kostov, [*Descartes’ rule of signs and moduli of roots*](https://doi.org/10.5486/PMD.2020.8640), *Publicationes Mathematicae Debrecen* **96** (2020), nos. 1–2, 161–184. Locators for [arXiv:1904.10694v1](https://arxiv.org/pdf/1904.10694v1): §1 and Notation 1, pp. 1–2 (signs, moduli and multiplicities); §4, Theorem 2 and (4.1), p. 8; proof, pp. 8–9.
