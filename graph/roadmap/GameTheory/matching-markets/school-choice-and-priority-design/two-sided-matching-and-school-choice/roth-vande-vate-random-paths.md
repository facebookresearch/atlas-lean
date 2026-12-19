# Random paths to stability

In a marriage market, from any matching there is a finite sequence of matchings, each obtained by satisfying a blocking pair or blocking individual, that ends at a stable matching; hence randomly chosen blocks converge to stability with probability one.

**Setting.** A marriage market has finite disjoint sets $M$ and $W$ and strict preferences over the other side together with remaining single. For a matching $\mu$, a blocking pair is $(m,w)$ with $w\,P_m\,\mu(m)$ and $m\,P_w\,\mu(w)$; a blocking individual is an agent $a$ with $a\,P_a\,\mu(a)$. Satisfying a blocking pair $(m,w)$ produces the matching in which $m$ and $w$ are matched, their previous partners become single, and all other pairs are unchanged; satisfying a blocking individual $a$ makes $a$ and her partner single.

**Theorem (Roth and Vande Vate 1990).** For every matching $\mu$ there is a finite sequence $\mu=\mu_0,\mu_1,\dots,\mu_T$ such that each $\mu_{t+1}$ is obtained from $\mu_t$ by satisfying a blocking pair or a blocking individual of $\mu_t$, and $\mu_T$ is stable.

**Corollary.** Consider a random process that, at each step, satisfies one blocking pair or blocking individual of the current matching, each available block being chosen with probability at least some fixed $\varepsilon>0$. Then from any initial matching the process reaches a stable matching in finite time with probability one.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. E. Roth and J. H. Vande Vate, Random Paths to Stability in Two-Sided Matching, Econometrica 58(6) (1990) 1475-1480: [doi:10.2307/2938326](https://doi.org/10.2307/2938326).
