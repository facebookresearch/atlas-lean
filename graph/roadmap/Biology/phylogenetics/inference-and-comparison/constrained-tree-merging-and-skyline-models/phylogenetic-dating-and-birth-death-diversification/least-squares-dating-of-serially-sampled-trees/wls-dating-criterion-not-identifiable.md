# With contemporaneous tips the rate is not identifiable

Let $n$ and $s$ be natural
numbers, $s$ the number of sites, and let
$\varphi(\omega, t) = \sum_{i=2}^{2n-1} w_i (b_i - \omega (t_i - t_{a(i)}))^2$, with
$w_i = 1/\hat\sigma_i^2$ and $\hat\sigma_i^2 = (b_i + c/s)/s$, be the criterion
`wlsDatingCriterion` for real branch lengths $b_i$, a real $c$, the real rate $\omega$ and the real
internal dates $t = (t_1, \dots, t_{n-1})$. If every node $i \in \{2, \dots, 2n - 1\}$ has its
parent $a(i)$ among the internal nodes $1, \dots, n - 1$ and every tip has the same date $t_0$,
then for every rate $\omega$, internal dates $t$ and rate $\omega' \ne 0$ there are internal
dates $t'$ with $\varphi(\omega', t') = \varphi(\omega, t)$; and for every minimizer of $\varphi$
over $\omega > 0$ and every rate $\omega' > 0$ there is a minimizer of $\varphi$ over
$\omega > 0$ with rate $\omega'$.

## Sources

- T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97, Eq. (2); the statement is not from the source.
