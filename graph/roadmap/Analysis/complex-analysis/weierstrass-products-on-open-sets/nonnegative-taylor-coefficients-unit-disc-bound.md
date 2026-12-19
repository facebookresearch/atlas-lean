# Unit-disc bound for a Taylor series with nonnegative coefficients

**Lemma (Lebl, Lemma 8.2.2).** Let $f$ be holomorphic on a neighborhood of the closed unit disc in $\mathbb C$. Suppose $f^{(n)}(0)$ is a nonnegative real number for every integer $n\ge 0$, with $f^{(0)}=f$. Then $f(1)$ is a nonnegative real number and $|f(w)|\le f(1)$ for every $w$ with $|w|\le 1$.

**Proof.** The Taylor series of $f$ at zero converges on a larger concentric disc. Its coefficients $c_n=f^{(n)}(0)/n!$ are nonnegative, so for $|w|\le 1$,

$$|f(w)|\le \sum_{n=0}^{\infty} c_n |w|^n\le \sum_{n=0}^{\infty} c_n=f(1).$$

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): expand about zero on a disc whose radius is greater than one.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.2.1, Lemma 8.2.2, p. 200.
