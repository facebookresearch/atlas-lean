# The weights of the weighted least-squares dating criterion are positive

Let $n$ and $s$
be natural numbers with $s \ge 1$, the number of sites, let $c > 0$ be real, and let the real
branch lengths satisfy $b_i \ge 0$ for $2 \le i \le 2n - 1$. Then for $2 \le i \le 2n - 1$ the
weight $w_i = 1/\hat\sigma_i^2$ of the criterion `wlsDatingCriterion`, with
$\hat\sigma_i^2 = (b_i + c/s)/s$, is positive; for $n \le 1$ there is no such $i$.

## Sources

- T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97, Eq. (4), which gives the variance estimates; their positivity is derived here.
