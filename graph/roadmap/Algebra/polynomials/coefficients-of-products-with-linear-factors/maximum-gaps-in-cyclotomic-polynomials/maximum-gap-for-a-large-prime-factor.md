# Largest support gap of a cyclotomic polynomial with a large prime factor

Let $m$ be a positive odd integer such that no prime square divides $m$, and let $p$ be a prime with $p>m$. For $N\ge1$, write $\Phi_N(X)\in\mathbb Z[X]$ for the ordinary cyclotomic polynomial: the product of $X-\zeta$ over the complex roots of unity $\zeta$ of multiplicative order exactly $N$.

List the exponents with nonzero coefficient in $\Phi_{mp}$ as $e_0<e_1<\cdots<e_r$. Then

$$
\max_{0\le i<r}(e_{i+1}-e_i)=\varphi(m),
$$

where $\varphi(m)$ is Euler’s totient. A gap here is the difference of exponents, not the number of zero coefficients strictly between them.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) specifies the prime $p$ and the primes in the square-freeness condition on $m$; [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) counts the reduced residue classes modulo $m$.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) specifies which elements of $\mathbb C^\times$ occur in the defining product (v3, p. 1).
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the coefficient function, here with values in $\mathbb Z$; its nonzero indices form the ordered support used in Definition 10 (v3, p. 7).
- [Maximum gap in the support of a polynomial](../../univariate-polynomial-arithmetic/maximum-gap-in-the-support-of-a-polynomial.md)

## Proof depends on

- For $m>1$, Lemma 13 (v3, p. 7) expresses the maximum gap in terms of gaps inside and between the polynomial blocks of §2.
- Lemmas 14–18 and the final proof (v3, pp. 7–10) bound each of these block gaps by $\varphi(m)$ and identify a gap attaining that value.
- For $m=1$, the prime-index cyclotomic polynomial is the geometric sum $1+X+\cdots+X^{p-1}$.
- [Maximum gap at a prime cyclotomic index](support-gap-at-a-prime-index.md)

## Expansion

Formalize the maximum over successive entries of the ordered support and prove the equality in Theorem 1.

## Sources

- Ala’a Al-Kateeb, Mary Ambrosino, Hoon Hong and Eunjeong Lee, [*Maximum gap in cyclotomic polynomials*](https://doi.org/10.1016/j.jnt.2021.04.013), *Journal of Number Theory* **229** (2021), 1–15. Locators for [arXiv:1911.11667v3](https://arxiv.org/pdf/1911.11667v3): cyclotomic convention p. 1; Theorem 1 (Main) p. 2; Definition 10 p. 7; proof in §3, pp. 7–10. On pp. 1–2 the authors credit Hong–Lee–Lee–Park for the binary case and cite Ambrosino and Ambrosino–Hong–Lee for the conjecture.
- Mathlib, [prime-index cyclotomic polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L364-L370), for the geometric sum.
