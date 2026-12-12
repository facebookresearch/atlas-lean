# The weighted least-squares dating criterion need not be convex

Take the tree with root
$1$ and tips $2$ and $3$ dated $0$ and $1$, both branch lengths $2$, a natural number $s \ge 1$ of
sites and a real $c > 0$. Its criterion `wlsDatingCriterion`, at the real rate $\omega$ and the
real internal date $t_1$, is
$\varphi(\omega, t_1) = w (2 - \omega (0 - t_1))^2 + w (2 - \omega (1 - t_1))^2$, with the common
weight $w = 1/\hat\sigma^2$ and $\hat\sigma^2 = (2 + c/s)/s$. It is not convex on
$\{\omega > 0\} \times \mathbb R$: $\varphi = w$ at $(1, -2)$ and $\varphi = 4w$ at $(2, -1)$, but
$\varphi = 3.125\,w > 2.5\,w$ at their midpoint.

## Sources

- T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97, Eq. (2); the example is not from the source.
