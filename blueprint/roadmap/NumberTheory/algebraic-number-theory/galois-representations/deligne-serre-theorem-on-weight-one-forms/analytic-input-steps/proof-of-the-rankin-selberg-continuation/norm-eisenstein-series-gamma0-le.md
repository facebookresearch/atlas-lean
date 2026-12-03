# Comparison with the Epstein series

For $z = x + iy$ with $y > 0$ and
$\sigma = \operatorname{Re} s > 1$, $|E_N(z, s)| \le |E_N(z, \sigma)|$ and
$|E_N(z, \sigma)| \le |Z(z, \sigma)|$, where
$Z(z, \sigma) = \sum_{(m, n) \neq 0} y^\sigma |m + n z|^{-2\sigma}$
is `MetaMathlibExt.epsteinSeries`;
$E_N(z, \sigma)$ and $Z(z, \sigma)$ are nonnegative reals, so
these are the bounds $|E_N(z, s)| \le E_N(z, \sigma) \le Z(z, \sigma)$. The terms of $E_N$ are
terms of $Z$ at distinct nonzero pairs.
