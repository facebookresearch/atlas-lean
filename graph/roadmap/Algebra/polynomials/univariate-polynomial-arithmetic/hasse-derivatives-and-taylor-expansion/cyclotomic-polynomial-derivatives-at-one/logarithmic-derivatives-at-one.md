# Logarithmic derivatives of a cyclotomic polynomial at one

Let $n\ge 2$ and $k\ge 1$ be integers. Write $\Phi_n$ for the monic polynomial having each primitive $n$th root of unity as a simple root and no other roots. Use $(\log\Phi_n)^{(k)}$ to denote the $(k-1)$st ordinary derivative of the rational function $\Phi_n'/\Phi_n$. Its value at $1$ is defined since $\Phi_n(1)\ne 0$.

Let $B_j^+=B_j(1)$ be the Bernoulli numbers obtained by evaluating the Bernoulli polynomials at $1$, so $B_1^+=+1/2$. Use the signed Stirling number $s(k,j)$, the coefficient of $x^j$ in $x(x-1)\cdots(x-k+1)$. For $j\ge 1$ put $J_j(n)=n^j\prod_{p\mid n}(1-p^{-j})$, where the product runs over the distinct prime divisors of $n$. Then

$$(\log\Phi_n)^{(k)}(1)=\sum_{j=1}^k \frac{B_j^+\,s(k,j)}{j}\,J_j(n).$$

## Depends on

- [Cyclotomic fields](../../../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/README.md), for $\Phi_n$; the product over primitive roots is (2.2) on v2 p. 5.
- [Bernoulli numbers and polynomials](../../../../../NumberTheory/special-numbers/bernoulli-numbers/README.md), with the evaluation-at-one convention of v2 §2.4.
- [Signed Stirling numbers of the first kind](../../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/signed-stirling-first.md) and [Falling factorial in terms of signed Stirling numbers](../../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/desc-pochhammer-eq-sum-signed-stirling-f.md), for the signed coefficient convention.
- [Jordan's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient.md).

## Proof depends on

- Herrera-Poyatos–Moree, (3.2) on v2 p. 10, expresses the logarithmic derivatives as a Möbius-weighted sum for the polynomials $1+x+\cdots+x^{d-1}$. Their (3.8) and Theorem 3.2 (pp. 11–12) evaluate the needed derivatives at $1$.
- [Möbius sum for Jordan's totient](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-eq-sum-moebius.md), for the divisor sum left after the constant terms cancel.

## Expansion

Use the geometric-sum calculation and divisor sum in the proof of Theorem 3.3 (v2, p. 13).

## Sources

- A. Herrera-Poyatos and P. Moree, [*Coefficients and higher order derivatives of cyclotomic polynomials: old and new*](https://doi.org/10.1016/j.exmath.2019.07.003), *Expositiones Mathematicae* **39** (2021), no. 3, 309–343. Locators refer to the authors’ [arXiv:1805.05207v2](https://arxiv.org/pdf/1805.05207v2): Theorem 3.3, p. 13; the meaning of the logarithmic derivative is specified in §2.8, p. 10. The authors relate this formula to D. H. Lehmer’s earlier identity in (3.9), p. 13.
