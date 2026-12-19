# Gaussian central window for large-power coefficients

Let $A$ and $B$ be fixed analytic germs with nonnegative Taylor coefficients. Assume $A$ is nonzero, $B(0)>0$, and $\gcd\{j:[z^j]B(z)>0\}=1$. Let $R>1$ be the radius of $B$ and assume the radius of $A$ is at least $R$. Put $\mu=B'(1)/B(1)$ and $\sigma^2=B''(1)/B(1)+B'(1)/B(1)-(B'(1)/B(1))^2$, with $\sigma>0$. For positive integer $n$ and nonnegative integer $N$, put $x=(N-\mu n)/\sqrt n$. Then for $x$ in any fixed bounded interval, uniformly over these $N$ as $n\to\infty$,

$$\frac{[z^N](A(z)B(z)^n)}{A(1)B(1)^n}=\frac{e^{-x^2/(2\sigma^2)}}{\sigma\sqrt{2\pi n}}\left(1+O(n^{-1/2})\right).$$

## Proof depends on

- [Uniform asymptotic expansion for large-power coefficients](uniform-expansion-of-large-power-coefficients.md)
- [Mean and variance of the Boltzmann size](boltzmann-size-moments.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.8.3, Theorem VIII.9, Eqs. (85)–(87) and proof, pp. 592–593; §VIII.8.1, (L1)–(L3), p. 586](https://ac.cs.princeton.edu/home/AC.pdf).
