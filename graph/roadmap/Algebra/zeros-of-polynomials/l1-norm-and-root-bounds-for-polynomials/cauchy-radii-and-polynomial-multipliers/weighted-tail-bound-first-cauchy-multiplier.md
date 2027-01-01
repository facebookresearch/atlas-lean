# Weighted tail bound for the first Cauchy multiplier

**Lemma (Melman, §2, Theorem 2.1, equation (5), scalar case).** Let $p(z)=\sum_{j=0}^n a_jz^j\in\mathbb C[z]$ have three largest exponents with nonzero coefficients $n$, $n-k$, and $n-k-\ell$, where $k,\ell>0$ are integers. Put $a=a_n$, $b=a_{n-k}$, $c=a_{n-k-\ell}$, and let $x=\rho(p)$ be the Cauchy radius of $p$. With $q(z)=(az^{k+\ell}-bz^\ell-c)p(z)$, write

$$q(z)=a^2z^{n+k+\ell}+\sum_{j=0}^{n+k+\ell-1}d_jz^j.$$

Then

$$\sum_{j=0}^{n+k+\ell-1}|d_j|x^j\le |a|^2x^{n+k+\ell}.$$

## Proof

Set $W=\sum_{j=0}^{n-k}|a_j|x^j$, $V=W-|b|x^{n-k}$, and $U=V-|c|x^{n-k-\ell}$. In the common expansion take $m=\ell$ and $M=c$. The two degree-$n$ contributions $ac z^n$ and $-ca z^n$ cancel. By the coefficient triangle inequality, the weighted tail is at most

$$|b|^2x^{n-k+\ell}+|a|x^{k+\ell}U+|b|x^\ell V+|c|W.$$

Substituting the definitions of $U,V$ and the Cauchy balance $W=|a|x^n$ gives $|a|^2x^{n+k+\ell}$.

## Depends on

- [Cauchy radius of a scalar polynomial](scalar-cauchy-radius.md)

## Proof depends on

- [Coefficient expansion for a multiplier built from leading gaps](leading-gap-multiplier-expansion.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the coefficient triangle inequality.

## Sources

- A. Melman, [*Improved Cauchy radius for scalar and matrix polynomials*](https://doi.org/10.1090/proc/13826), *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 613–624. [arXiv:1709.03040v1](https://arxiv.org/pdf/1709.03040v1), §2, proof of Theorem 2.1, equations (2)–(5), pp. 3–4; scalar specialization in §3, proof of Theorem 3.1(1), p. 9.
