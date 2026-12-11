# Line-envelope representation of interacting trajectories

Let the input $t, a$ of size $n$
be ordered, let $\ell_i$ be its continued lines and $\ell^r$ their upper envelope $\ell^r_n$, with
right slope $\sigma$ and left slope $\sigma^-$ (the largest and the smallest slope of the lines on
$\ell^r$), and let $b_i$ be the birth time of $i$. Then:

* for $i \le n$ and $s \ge 0$: $h_i(s) = 0$ if $s < b_i$; $h_i(s) = 0$ if
  $\ell_i(e) - \ell^r(e) + 1 \le 0$ for some $e$ with $b_i < e \le s$; and
  $h_i(s) = \ell_i(s) - \ell^r(s) + 1$ otherwise;
* $s$ is a resident change time if and only if $s > 0$ and $\sigma^-(s) < \sigma(s)$;
* $f(s) = \sigma(s)$ for every $s \ge 0$;
* for $s > 0$, $\varrho(s)$ is the least index among the lines on $\ell^r$ at $s$ with the largest
  slope (derived here);
* at every $s$, $\ell^r$ has the right derivative $\sigma(s)$ and the left derivative $\sigma^-(s)$
  (derived here).

The first three clauses are stated in the source for non-degenerate inputs; here they hold for every
ordered input (derived here).

## Sources

- Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Lemma 2.7; numbering of arXiv:2502.11561v4 (the version read).
