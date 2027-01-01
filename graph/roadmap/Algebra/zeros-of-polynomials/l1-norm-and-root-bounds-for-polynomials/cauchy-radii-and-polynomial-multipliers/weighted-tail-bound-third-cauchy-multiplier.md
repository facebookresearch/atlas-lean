# Weighted tail bound for the third Cauchy multiplier

**Lemma (Melman, §2, Theorem 2.1, estimate following equation (9), scalar case).** Let $p(z)=\sum_{j=0}^n a_jz^j\in\mathbb C[z]$ have three largest exponents with nonzero coefficients $n$, $n-k$, and $n-2k$, where $k>0$ is an integer. Put $a=a_n$, $b=a_{n-k}$, $c=a_{n-2k}$, and let $x=\rho(p)$ be the Cauchy radius of $p$. With $q(z)=(az^{2k}-bz^k-c+b^2/a)p(z)$, write

$$q(z)=a^2z^{n+2k}+\sum_{j=0}^{n+2k-1}d_jz^j.$$

Then

$$\sum_{j=0}^{n+2k-1}|d_j|x^j\le |a|^2x^{n+2k}.$$

## Proof

Set $W=\sum_{j=0}^{n-k}|a_j|x^j$, $V=W-|b|x^{n-k}$, and $U=V-|c|x^{n-2k}$. In the common expansion take $m=\ell=k$ and $M=c-b^2/a$. The degree-$n$ contributions $ac$, $-b^2$, and $-Ma$ sum to zero. The coefficient triangle inequality therefore bounds the weighted tail by

$$|a|x^{2k}U+|b|x^kV+|c-b^2/a|W.$$

Use $|c-b^2/a|\le |c|+|b|^2/|a|$, then substitute the definitions of $U,V$ and the Cauchy balance $W=|a|x^n$. The resulting upper bound is $|a|^2x^{n+2k}$.

## Depends on

- [Cauchy radius of a scalar polynomial](scalar-cauchy-radius.md)

## Proof depends on

- [Coefficient expansion for a multiplier built from leading gaps](leading-gap-multiplier-expansion.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the coefficient and constant-term triangle inequalities.

## Sources

- A. Melman, [*Improved Cauchy radius for scalar and matrix polynomials*](https://doi.org/10.1090/proc/13826), *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 613–624. [arXiv:1709.03040v1](https://arxiv.org/pdf/1709.03040v1), §2, proof of Theorem 2.1, equation (4), p. 3, and equations (8)–(9) and the following estimate, p. 5; scalar specialization in §3, proof of Theorem 3.1(1), p. 9.
