# Clausen's relation for $_2F_1(1/4, 3/4; 1)$

For every real $x$ with
$(1 - \sqrt{2})/2 < x < 1/2$,

$$
{}_2F_1\Bigl(\tfrac14, \tfrac34; 1; x\Bigr)^2
  = {}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; 4x(1-x)\Bigr).
$$

Here ${}_2F_1$ is `ordinaryHypergeometric`, and ${}_3F_2(a; b; z)$ is the sum at $z$ of the
generalized hypergeometric series with upper parameters $a$ and lower parameters $b$, that is,

$$
{}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; z\Bigr)
  = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} z^n,
$$

with $(y)_n = y(y+1)\cdots(y+n-1)$ the rising factorial. On this interval $|x| < 1$ and
$|4x(1-x)| < 1$, so both sides are sums of absolutely convergent series; the interval is the set
of real $x < 1/2$ with $|4x(1-x)| < 1$.

## Sources

- J. Guillera, "The fastest series for 1/π due to Ramanujan. Proofs from modular polynomials", arXiv:1911.03968v13, §1.2 (Clausen's relation, case $s = 4$, stated there for $\operatorname{Re} x < 1/2$).
