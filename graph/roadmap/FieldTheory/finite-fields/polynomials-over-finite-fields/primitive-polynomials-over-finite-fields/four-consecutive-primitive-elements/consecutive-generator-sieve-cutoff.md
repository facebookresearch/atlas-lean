# Congruence-dependent cutoff for the consecutive-generator sieve

Let $p$ be an odd prime, let $n\ge 1$ and $3\le r\le p$ be integers, and put $q=p^n$. Let $e$ be a positive divisor of $q-1$, required to be even if $q\equiv 3\pmod 4$. Let $L$ be the set of primes dividing $q-1$ but not $e$, put $s=|L|$, and let $\omega$ be the number of distinct prime divisors of $q-1$. Set $\delta=1-r\sum_{\ell\in L}1/\ell$, with the empty sum equal to zero, and assume $\delta>0$. The cutoff used by the congruence-split sieve for a run of length $r$ is

$$
T(q,r,e)=\left(c\left(\frac{rs-1}{\delta}+2\right)2^{r(\omega-s)}\right)^2,
$$

where $c=r-1$ if $q\equiv 1\pmod 4$ and $c=(r-1)/2$ if $q\equiv 3\pmod 4$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Tamiru Jarso and Tim Trudgian, “Four consecutive primitive elements in a finite field,” Mathematics of Computation 91 (2022), 1521–1532, doi:10.1090/mcom/3716; arXiv:2109.11691v1, §2.2, equations (2.1) and (2.2), p. 4, and §3, Algorithm 1, p. 5 (assignment of the sieve cutoff).
