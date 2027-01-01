# Jackson's theorem for $k$ times continuously differentiable functions

Let $n$ and $k$ be integers with $n \ge k - 1 \ge 0$, and let $f$ be a real- or complex-valued function on $[-1, 1]$ whose derivatives $f', \ldots, f^{(k)}$ exist and are continuous on the closed interval $[-1, 1]$. Let $\mathcal P_n$ be the space of polynomials $c_0 + c_1 x + \cdots + c_n x^n$ of degree at most $n$ with complex coefficients, and let $\|g\|_\infty = \max_{x \in [-1, 1]} |g(x)|$. Then

$$
\inf_{p \in \mathcal P_n} \|f - p\|_\infty \le \Big(\frac{\pi}{2}\Big)^k \frac{1}{(n + 1) n \cdots (n - k + 2)} \, \big\|f^{(k)}\big\|_\infty ,
$$

where the denominator is the product of the $k$ integers $n + 1, n, \ldots, n - k + 2$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Weierstrass approximation theorem on the unit interval](../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md): density without a rate

## Sources

- *Polynomial approximation and interpolation*, lecture notes for AMSC/CMSC 666 (Numerical Analysis), University of Maryland, PDF of 4 September 2014, <https://www.math.umd.edu/~petersd/666/amsc666notes02.pdf>: Definition 1.1, p. 1, and Theorem 1.9 (Jackson theorem for $C^k[-1,1]$), p. 6, proved from Theorem 1.8 as Theorem 1.7 is proved from Theorem 1.5.
