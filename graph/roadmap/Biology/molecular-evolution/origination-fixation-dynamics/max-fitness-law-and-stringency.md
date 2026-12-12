# Law of the maximum fitness, and the best split at equal rates

Let $n \ge 1$, let
$Y_0, \dots, Y_{n-1}$ be independent real random variables and let $\Delta x \ge 0$. Let
$M_{n_{\mathrm{low}}}$ be the maximum fitness of the $n$ mutants when the first $n_{\mathrm{low}}$
are mutants of the less-fit parent and $Y_i$ is the fitness effect of mutant $i$, and let $F_r$
be the distribution function of the exponential law of rate $r$.

Law: if $n_{\mathrm{low}} \le n$ and $Y_i$ has the exponential law of rate
$r_{\mathrm{low}} > 0$ for $i < n_{\mathrm{low}}$ and of rate $r_{\mathrm{high}} > 0$ otherwise,
then for every real $t$

$$P(M_{n_{\mathrm{low}}} \le t) = F_{r_{\mathrm{low}}}(t + \Delta x)^{n_{\mathrm{low}}}\,
  F_{r_{\mathrm{high}}}(t)^{n - n_{\mathrm{low}}}.$$

Equal rates: if every $Y_i$ has the exponential law of a common rate $r > 0$, then

$$\mathbb E[M_0] = \frac{H_n}{r}, \qquad H_n = \sum_{i=1}^{n} \frac1i,$$

and for every $n_{\mathrm{low}}$, $M_{n_{\mathrm{low}}} \le M_0$ at every point,
$P(M_0 \le t) \le P(M_{n_{\mathrm{low}}} \le t)$ for every real $t$, and
$\mathbb E[M_{n_{\mathrm{low}}}] \le \mathbb E[M_0]$, with strict inequality when $\Delta x > 0$
and $n_{\mathrm{low}} \ge 1$.

The source's version: Alpay and Desai take $\Delta x > 0$ and $n_{\mathrm{low}} \le n$, state the
expected maximum $\sum_{i=1}^n 1/(\lambda i)$ of $n$ independent exponential random variables
with rate $\lambda$, and state that if $\lambda_{\mathrm{low}} = \lambda_{\mathrm{high}}$, then
$n_{\mathrm{low}} = 0$ clearly maximizes $M$.

## Sources

- B. A. Alpay and M. M. Desai, *Effects of selection stringency on the outcomes of directed evolution*, PLoS ONE 19 (2024) e0311438 (the published version, read on PubMed Central, PMC11472920): Results, "Diversification can help explore heterogeneous DFEs", and Methods, "Two-parent model". The law of $M_{n_{\mathrm{low}}}$, the comparison $M_{n_{\mathrm{low}}} \le M_0$ under shared fitness effects, and the comparisons of the laws and of the means are derived here.
