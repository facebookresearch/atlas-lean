# Isolating one prime in the fixed-parameter Laguerre coefficients

Fix coprime integers $\lambda,\mu$ with $\mu>0$ and $\lambda/\mu$ not a negative integer. For $0\le j\le n$ put

$$
c_j=\prod_{i=j+1}^n(\mu i+\lambda),\qquad c_n=1.
$$

For every sufficiently large integer $n$ there is a prime $p$ with $n/2<p<n-2$ and $p\equiv\lambda\pmod\mu$ such that $k=(p-\lambda)/\mu$ satisfies $n-p<k\le p$. Among the factors with $1\le i\le n$, only the one at $i=k$ is divisible by $p$, and it equals $p$. Thus

$$
v_p(c_j)=\begin{cases}1&0\le j<k,\\0&k\le j\le n.\end{cases}
$$

## Depends on

- For a prime $p$, $v_p$ is the additive valuation on $\mathbb Q$ with $v_p(p)=1$ and $v_p(0)=+\infty$.
- Congruence of integers modulo a positive integer and coprimality.

## Proof depends on

- [Prime number theorem in arithmetic progressions](../../../../../NumberTheory/distribution-of-primes/primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/prime-number-theorem-arithmetic-progress.md) for a fixed reduced residue class and modulus at least two.
- [Valuation of a finite product](../../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/padic-val-rat-finset-prod.md)
- If $p\nmid\mu$, two indices with $p\mid \mu i+\lambda$ are congruent modulo $p$.

## Expansion

Check the source for the parameter convention. Choose two fixed fractions strictly between $\mu/(\mu+1)$ and one. Use modulus two for $\mu=1$ and treat the sign of $\lambda$ separately in that case.

## Sources

- Farshid Hajir, *On the Galois group of generalized Laguerre polynomials*, DOI 10.5802/jtnb.505, for the fixed-parameter problem.
