# The rightmost Newton slope of a negative-parameter Laguerre polynomial

Let $n\ge1$ and $r\ge0$ be integers and let $p$ be prime. For $0\le t\le n$, set $b_t=\binom{n}{t}\prod_{s=1}^{t}(r+s)$, with the empty product equal to $1$. These are the coefficients of $P_{n,r}(x)=\sum_{j=0}^{n}b_{n-j}x^j$ in descending exponent order. For a positive integer $a$, let $\nu_p(a)$ be the exponent of $p$ in $a$, and let $\sigma_p(a)$ be the sum of its base-$p$ digits. Let $M_p$ be the slope of the rightmost edge of the lower convex hull of $(t,\nu_p(b_t))$ for $0\le t\le n$, read from left to right. Then $M_p=\max_{1\le j\le n}\mu_j$, where

$$\mu_j=\frac{\nu_p(b_n)-\nu_p(b_{n-j})}{j}=\frac{j-\sigma_p(j)}{(p-1)j}+\frac{\nu_p\!\left(\binom{n+r}{r}\right)-\nu_p\!\left(\binom{n+r-j}{r}\right)}{j}.$$

Here $\binom{a}{b}=a!/(b!(a-b)!)$ for integers $0\le b\le a$, with $0!=1$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Legendre's formula with integer summands](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-07/legendre-sum9.md)

## Sources

- Ankita Jindal, Shanta Laishram and Ritumoni Sarma, Irreducibility and Galois groups of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$, Journal of Number Theory 183 (2018), 388–406, doi:10.1016/j.jnt.2017.08.003; arXiv:1901.01071v1, Remark 3.3, p. 6.
