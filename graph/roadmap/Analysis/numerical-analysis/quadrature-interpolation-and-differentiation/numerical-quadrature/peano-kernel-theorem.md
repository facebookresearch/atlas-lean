# Peano kernel theorem

Let $a < b$ be real numbers and $n$ a natural number. Consider a functional

$$L f = \sum_i c_i f^{(k_i)}(x_i) + \int_a^b w(x) f(x)\,dx$$

with finitely many nodes $x_i \in [a, b]$, orders $k_i \le n$, real coefficients $c_i$ and a weight $w$ integrable on $[a, b]$; nodes may repeat, and the coefficients and the weight may have any sign. Derivatives are taken within $[a, b]$, so they are one-sided at $a$ and $b$. Suppose that $L p = 0$ for every real polynomial $p$ of degree at most $n$. Then for every $f$ with $n + 1$ continuous derivatives on $[a, b]$,

$$L f = \int_a^b K(t) f^{(n+1)}(t)\,dt,$$

where $K$ is the Peano kernel of $L$,

$$K(t) = \sum_i c_i \frac{(x_i - t)_+^{n - k_i}}{(n - k_i)!} + \int_a^b w(x) \frac{(x - t)_+^n}{n!}\,dx,$$

and $(x - t)_+^m$ is read as $0$ for $x \le t$, also when $m = 0$.

## Sources

- M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981 (not read; unverified).
