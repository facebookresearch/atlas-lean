# Benjamini–Yekutieli over causal nulls

Let $T$ be a measurable treatment event on a
probability space, $X$ a measurable covariate with finitely many values, $e(x) = P(T \mid X = x)$
the propensity score, and for endpoints $j = 1, \dots, m$ potential outcomes $Y_{0j}, Y_{1j}$ with
observed outcome $Y_j = Y_{1j}$ on $T$ and $Y_{0j}$ off $T$. The causal nulls are the endpoints with
integrable $Y_{1j} - Y_{0j}$ and $\mathbb{E}[Y_{1j} - Y_{0j}] = 0$; p-values are calibrated if $p_j$
is valid whenever the weighted outcome difference
$\mathbf 1_TY_j/e(X) - \mathbf 1_{T^c}Y_j/(1 - e(X))$ is integrable with expectation zero, that
expectation being the inverse-probability-weighted contrast of $Y_j$. Suppose every causal-null
endpoint has measurable, integrable potential outcomes and is strongly ignorable given $X$
(positivity and exchangeability), and the p-values are calibrated. If the p-values are measurable
and $q \in [0, 1]$, Benjamini–Hochberg at the reduced level $q/H_m$, $H_m = \sum_{k=1}^m1/k$, has
false discovery rate over the causal nulls at most $q|H_0|/m$, under arbitrary dependence. Divisions
use $x/0 = 0$, including when $m = 0$.

## Sources

- Benjamini & Yekutieli (2001), Theorem 1.3, for the harmonic adjustment and the FDR bound, not the causal identification.
