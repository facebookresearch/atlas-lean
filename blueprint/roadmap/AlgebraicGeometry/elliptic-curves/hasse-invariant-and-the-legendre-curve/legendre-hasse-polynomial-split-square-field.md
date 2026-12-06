# The Legendre Hasse polynomial splits over the square field

Let $p$ be an odd prime, $m=(p-1)/2$, and
$H_p(X)=\sum_{i=0}^m\binom mi^2X^i\in\mathbb F_p[X]$. In $\mathbb F_{p^2}[X]$ the factorization is

$$
H_p(X)=\prod_{\substack{\lambda\in\mathbb F_{p^2}\setminus\{0,1\}\\
                         E_\lambda\text{ supersingular}}}(X-\lambda).
$$

In particular $H_p$ divides $X^{p^2}-X$ in $\mathbb F_p[X]$. Here
supersingularity is a geometric property of $E_\lambda$; the product is
indexed by parameters, not by $j$-invariants.

## Proof sketch

The geometric roots are simple, avoid $0,1$ and are exactly the parameters
of the supersingular Legendre models. Those parameters all belong to
$\mathbb F_{p^2}$ by the square-field result. This gives the factorization
because $H_p$ is monic. Every factor occurs in the square-free polynomial
$X^{p^2}-X$. Divisibility descends to $\mathbb F_p[X]$ by taking the
remainder under division by the monic $H_p$.

## Depends on

- [The binomial formula for the Legendre Hasse coefficient](legendre-hasse-coefficient-binomial-formula.md)
- [Legendre curve](legendre-curve.md)
- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [The Legendre Hasse polynomial has simple roots](legendre-hasse-polynomial-simple-roots.md)
- [Frobenius of a supersingular Legendre curve over the square field](supersingular-legendre-square-field-frobenius.md)

## Sources

- Roland Auer and Jaap Top, *Legendre elliptic curves over finite fields*, J. Number Theory 95 (2002), 303–312, [DOI](https://doi.org/10.1006/jnth.2001.2760); [author copy v1](https://arxiv.org/pdf/math/0106273v1), Proposition 2.2 and §3 immediately following Proposition 3.1, author pp. 3–6. Their Deuring polynomial differs from $H_p$ by the nonzero constant $(-1)^m$.
