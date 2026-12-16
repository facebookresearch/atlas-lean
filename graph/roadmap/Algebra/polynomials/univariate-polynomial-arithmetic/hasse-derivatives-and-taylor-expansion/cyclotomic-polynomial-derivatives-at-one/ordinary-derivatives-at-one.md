# Ordinary derivatives of a cyclotomic polynomial at one

Let $n\ge 2$ and $k\ge 0$ be integers, and let $\Phi_n$ be the $n$th cyclotomic polynomial. For each $1\le m\le k$, set

$$L_m(n)=\sum_{j=1}^m \frac{B_j^+\,s(m,j)}{j}\,J_j(n).$$

Here $B_j^+=B_j(1)$ uses $B_1^+=+1/2$, $s(m,j)$ is a signed Stirling number of the first kind, and $J_j$ is the Jordan totient of order $j$. Let $\mathcal B_k$ denote the complete exponential Bell polynomial on arguments indexed from $1$, with $\mathcal B_0=1$. The normalized ordinary derivative is

$$\frac{\Phi_n^{(k)}(1)}{\Phi_n(1)}=\mathcal B_k\bigl(L_1(n),\ldots,L_k(n)\bigr).$$

For $k=0$ the Bell polynomial has no arguments, and both sides are $1$.

## Depends on

- [Logarithmic derivatives of a cyclotomic polynomial at one](logarithmic-derivatives-at-one.md), for the cyclotomic polynomial and the arithmetic quantities $L_m(n)$.
- [Complete Bell polynomials](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/exponential-autonomous-functions/complete-bell-polynomial.md), using $x_i=L_{i+1}(n)$ in its zero-based sequence convention.
- [Comparing repeated ordinary differentiation with a Hasse derivative](../iterated-ordinary-derivative.md), for the ordinary derivative convention (not divided by $k!$).

## Proof depends on

- [Logarithmic derivatives of a cyclotomic polynomial at one](logarithmic-derivatives-at-one.md), to evaluate each derivative of $\log\Phi_n$ at $1$.
- [Faà di Bruno's formula for Taylor coefficients](../../../../../NumberTheory/zeta-l-functions/multiple-zeta-values/fa-di-bruno-s-formula-and-nested-sums-of-recipro/taylor-coeff-comp-eq-sum-partitions.md), applied to the exponential of $\log\Phi_n$ near $1$. This is the specialization (2.13) in Herrera-Poyatos–Moree, v2 p. 9; positivity at $1$ follows from their Lemma 2.2, p. 5.

## Expansion

Apply the exponential Bell identity to the logarithmic derivatives as in Theorem 3.4 (v2, p. 13), including the zeroth order.

## Sources

- A. Herrera-Poyatos and P. Moree, [*Coefficients and higher order derivatives of cyclotomic polynomials: old and new*](https://doi.org/10.1016/j.exmath.2019.07.003), *Expositiones Mathematicae* **39** (2021), no. 3, 309–343. Locators refer to the authors’ [arXiv:1805.05207v2](https://arxiv.org/pdf/1805.05207v2): Theorem 3.4, p. 13, with the complete Bell polynomials of §2.6. As recalled in Theorem 1.1, p. 2, the expanded formula for positive derivative orders is due to D. H. Lehmer (their reference [34], Theorem 3); Theorem 3.4 gives the Bell-polynomial form.
