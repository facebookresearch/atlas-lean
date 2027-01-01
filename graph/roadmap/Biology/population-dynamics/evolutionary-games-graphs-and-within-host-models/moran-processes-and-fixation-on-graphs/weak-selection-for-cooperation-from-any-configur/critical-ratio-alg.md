# An algorithm for the critical ratio

For a graph on the vertices `Fin N` given by
adjacency lists `adj`, a number $k$ and a configuration $\xi$ (with `ξ x` true for a cooperator),
the computation in `TimeM ℕ` that reads the list of every vertex $x$, counting its cooperating
neighbours $c_x$, and the list of every neighbour $y$ of $x$, counting the walks $x \sim y \sim z$
($z = x$ allowed) with $y$ cooperating and $z$ defecting; adds up $c_x$, these walk counts and the
natural numbers $c_x (k - c_x)$ over the vertices, where $k - c_x$ is $0$ when $c_x > k$; and
returns $k (N \bar f_1 \bar f_0 - \bar f_{10}) / D$ if $D > 0$ and $\infty$ otherwise, with
$\bar f_1 = \sum_x c_x / (kN)$, $\bar f_0 = (Nk - \sum_x c_x) / (kN)$, $\bar f_{10}$ the total
walk count over $k^2 N$, $\overline{f_1 f_0} = \sum_x c_x (k - c_x) / (k^2 N)$ and
$D = N \bar f_1 \bar f_0 - k \bar f_{10} - k \overline{f_1 f_0}$, the divisions by $kN$ and
$k^2 N$ reading $x / 0$ as $0$. Cost model: reading one entry of an adjacency list costs one unit,
and nothing else costs anything (the arithmetic, the recursion and building the results are free).

## Sources

- introduced here.
