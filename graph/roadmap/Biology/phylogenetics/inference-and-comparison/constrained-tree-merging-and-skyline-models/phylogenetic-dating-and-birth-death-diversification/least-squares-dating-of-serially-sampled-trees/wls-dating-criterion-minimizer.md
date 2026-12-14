# The weighted least-squares dating criterion has at most one minimizer with a positive rate

Let $n$ and $s \ge 1$ be natural numbers, $s$ the number of sites, let $c > 0$ be real, and let
the real branch lengths satisfy $b_i \ge 0$ for $2 \le i \le 2n - 1$. Let every node
$i \in \{2, \dots, 2n - 1\}$ have its parent $a(i)$ among the internal nodes $1, \dots, n - 1$,
let every internal node reach the root $1$ by iterating $a$, and let two tip dates differ, which
can happen only when $n \ge 2$. Let
$\varphi(\omega, t) = \sum_{i=2}^{2n-1} w_i (b_i - \omega (t_i - t_{a(i)}))^2$, with
$w_i = 1/\hat\sigma_i^2$ and $\hat\sigma_i^2 = (b_i + c/s)/s$, be the criterion
`wlsDatingCriterion` at the real rate $\omega$ and the real internal dates
$t = (t_1, \dots, t_{n-1})$; let $\psi(\omega, \beta)$ be the same criterion with rate $1$,
internal dates $\beta$ and tip dates $\omega t_i$; and let
$D = \{\omega > 0\} \times \mathbb R^{n-1}$. Then:

* $\varphi(\omega, t) = \psi(\omega, \omega t)$, so $\psi$ is the criterion in the variables
  $\beta_i = \omega t_i$;
* $\psi$ is strictly convex on $\mathbb R \times \mathbb R^{n-1}$ and has exactly one minimizer
  $(\omega^*, \beta^*)$;
* $(\omega, t) \mapsto (\omega, \omega t)$ is a bijection of $D$ onto itself;
* $\varphi$ has a minimizer on $D$ if and only if $\omega^* > 0$, and when $\omega^* > 0$ its
  minimizers on $D$ are exactly the point $(\omega^*, \beta^*/\omega^*)$.

## Sources

- T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97, Eq. (2b), which states that $\psi$ is a convex quadratic form with a unique minimum and that the criterion therefore has a unique minimum. The conditions that two tip dates differ and that $\omega^* > 0$ are derived here.
