# Scaling a series factorization to a prime-square constant term

**Lemma (Birmajer–Gil–Weiner, Lemma 3.3).** Let $p$ be an odd prime, let $m\ge\nu\ge 1$ be integers, and let $\alpha,\beta\in\mathbb Z$ satisfy $p\nmid\alpha$ and $p\nmid\beta$. If

$$f(X)=p^{2\nu}+p^m\beta X+\alpha X^2$$

factors into two nonunits in $\mathbb Z[[X]]$, then so does

$$\widehat f(X)=p^2+p^{m-\nu+1}\beta X+\alpha X^2.$$

The first two nonconstant coefficient equations force the normalized constant terms of the original factors $a(X)$ and $b(X)$ to be $p^\nu$ each. Substituting $p^{\nu-1}X$ and dividing each substituted factor by $p^{\nu-1}$ gives the two integer series factors of $\widehat f$, each with constant term $p$.

## Depends on

- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Sources

- Daniel Birmajer, Juan B. Gil and Michael D. Weiner, [*Factorization of quadratic polynomials in the ring of formal power series over $\mathbb Z$*](https://doi.org/10.1142/S021949880700265X), *Journal of Algebra and Its Applications* **6** (2007), no. 6, 1027–1037. [arXiv:0706.0725v1](https://arxiv.org/pdf/0706.0725v1), §3 and Lemma 3.3, pp. 6–7.
