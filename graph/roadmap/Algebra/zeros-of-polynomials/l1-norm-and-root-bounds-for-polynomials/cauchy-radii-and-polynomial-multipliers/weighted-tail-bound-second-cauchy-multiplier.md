# Weighted tail bound for the second Cauchy multiplier

**Lemma (Melman, §2, Theorem 2.1, estimate following equation (7), scalar case).** Let $p(z)=\sum_{j=0}^n a_jz^j\in\mathbb C[z]$ have three largest exponents with nonzero coefficients $n$, $n-k$, and $n-k-\ell$, where $k,\ell>0$ are integers. Put $a=a_n$, $b=a_{n-k}$, $c=a_{n-k-\ell}$, and let $x=\rho(p)$ be the Cauchy radius of $p$. With $q(z)=(az^{2k}-bz^k+b^2/a)p(z)$, write

$$q(z)=a^2z^{n+2k}+\sum_{j=0}^{n+2k-1}d_jz^j.$$

Then

$$\sum_{j=0}^{n+2k-1}|d_j|x^j\le |a|^2x^{n+2k}.$$

## Proof

Set $W=\sum_{j=0}^{n-k}|a_j|x^j$, $V=W-|b|x^{n-k}$, and $U=V-|c|x^{n-k-\ell}$. In the common expansion take $m=k$ and $M=-b^2/a$. The contribution $-b^2z^n$ cancels against the product of the multiplier’s constant term and $az^n$. By the coefficient triangle inequality, the weighted tail is at most

$$|a|\,|c|x^{n-\ell+k}+|a|x^{2k}U+|b|x^kV+\frac{|b|^2}{|a|}W.$$

Substituting the definitions of $U,V$ and the Cauchy balance $W=|a|x^n$ gives $|a|^2x^{n+2k}$.

## Depends on

- [Cauchy radius of a scalar polynomial](scalar-cauchy-radius.md)

## Proof depends on

- [Coefficient expansion for a multiplier built from leading gaps](leading-gap-multiplier-expansion.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the coefficient triangle inequality.

## Sources

- A. Melman, [*Improved Cauchy radius for scalar and matrix polynomials*](https://doi.org/10.1090/proc/13826), *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 613–624. [arXiv:1709.03040v1](https://arxiv.org/pdf/1709.03040v1), §2, proof of Theorem 2.1, equation (4), p. 3, and equations (6)–(7) and the following estimate, p. 4; scalar specialization in §3, proof of Theorem 3.1(1), p. 9.
