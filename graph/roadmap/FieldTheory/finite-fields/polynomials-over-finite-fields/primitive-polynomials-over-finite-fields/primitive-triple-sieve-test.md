# The numerical sieve test for three translates

Let $q$ be an odd prime power and $e$ a positive divisor of $q-1$. Write $\omega(e)$ for the number of distinct prime divisors of $e$, with $\omega(1)=0$. Put

$$
S=\{\ell : \ell\text{ is prime},\ \ell\mid q-1,\ \ell\nmid e\},\qquad
s=|S|,\qquad \delta=1-3\sum_{\ell\in S}\frac{1}{\ell}.
$$

Say that $e$ **passes the test for $q$** if $\delta>0$ and

$$
q>\left[2\left(\frac{3s-1}{\delta}+2\right)2^{3\omega(e)}\right]^2.
$$

The inequalities are strict and the arithmetic is rational. In particular, for $S=\varnothing$ use $s=0$, $\delta=1$ and $3s-1=-1$.

## Depends on

- [Prime-power factorization](../../../../NumberTheory/primes-primality/divisibility-factorization/reconstruction-from-prime-power-factors/a-positive-natural-number-is-the-product-of-its.md), for the distinct primes occurring in $q-1$ and $e$.

## Proof depends on

None; this is a definition.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, [*On consecutive primitive elements in a finite field*](https://arxiv.org/pdf/1410.6210v1), *Bulletin of the London Mathematical Society* **47** (2015), 418–426. In arXiv:1410.6210v1, §2, p. 2 defines $W(e)=2^{\omega(e)}$; the test is the hypothesis of Theorem 5, equation (6), p. 5, with $n=3$.
