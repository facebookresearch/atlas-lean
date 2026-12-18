# Weighted least-squares dating criterion

Let $n$ and $s$ be natural numbers, $a:\mathbb N\to\mathbb N$ a parent map, and $b,\mathrm{tip}:\mathbb N\to\mathbb R$ branch-length and tip-date data. Take real $c$, $\omega$ and internal dates $t_1,\ldots,t_{n-1}$. In the formula, the date $t_i$ is the internal date for $1\le i<n$ and is $\mathrm{tip}(i)$ otherwise. Set $\hat\sigma_i^2=(b_i+c/s)/s$. The weighted least-squares dating criterion is

$$\varphi(\omega, t_1, \dots, t_{n-1}) \;=\; \sum_{i=2}^{2n-1} w_i\,\bigl(b_i - \omega\,(t_i - t_{a(i)})\bigr)^2, \qquad w_i = 1/\hat\sigma_i^2 .$$

A quotient with denominator $0$, and the inverse of $0$, are read as $0$. So for $s = 0$ every weight is $0$ and $\varphi$ is $0$, and a branch with $b_i = -c/s$ has weight $0$. For $n \le 1$ the sum is empty and $\varphi$ is $0$.

## Remarks

The source's claims beyond the statement above. To et al. (2016, “Preliminaries and Notation”) number the nodes of a rooted binary tree with $n$ tips: the internal nodes from $1$ to $n-1$, with the root as node $1$, and the tips from $n$ to $2n-1$. With the tip dates known, they estimate the internal dates and the clock rate $\omega$, which is positive (“Outline of the Approach”). Their branch-length model (“Probabilistic Model and Objective Function”, Eqs. (1)–(4)) is $b_i=\omega(t_i-t_{a(i)})+\varepsilon_i$, with independent centred Gaussian errors of variance $\omega(t_i-t_{a(i)})/s$. They fit the model using the weights based on the smoothed variances $\hat\sigma_i^2$ above.

Results about the criterion are stated on pages of their own:

- [The weights of the weighted least-squares dating criterion are positive](wls-dating-criterion-weight-pos.md), for $s \ge 1$ sites, $c > 0$ and $b_i \ge 0$;
- [The weighted least-squares dating criterion has at most one minimizer with a positive rate](wls-dating-criterion-minimizer.md), through the variables $\beta_i = \omega t_i$;
- [The weighted least-squares dating criterion need not be convex](not-convex-on-wls-dating-criterion.md);
- [With contemporaneous tips the rate is not identifiable](wls-dating-criterion-not-identifiable.md);
- [Uncorrelated violations of the clock keep a Gaussian model](has-law-relaxed-clock.md).

## Sources

- T.-H. To, M. Jung, S. Lycett, O. Gascuel, "Fast dating using least-squares criteria and algorithms", *Systematic Biology* 65(1) (2016) 82–97, “Preliminaries and Notation”, “Probabilistic Model and Objective Function”, and “Outline of the Approach”, Eqs. (1)–(4), <https://doi.org/10.1093/sysbio/syv068> (PMC4678253).
