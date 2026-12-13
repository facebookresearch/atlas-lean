# Competitive exclusion under linear environmental white noise

Let $m \ge 1$
resources and $n > m$ species be given, with real death rates $\alpha_i$, a probability
measure $P$, a filtration, and $n$ independent standard real Brownian motions
$B_1, \dots, B_n$, adapted to the filtration, whose vector increments $B(t) - B(s)$,
$s \le t$, are independent of the past at time $s$; let $\Gamma^{\top} \Gamma = \sigma$.
Suppose $b_{ij} \ge 0$ and $\sum_j b_{ij} > 0$ for every species $i$, and the resources
are $R_j = \bar R_j - F_j$ with $F_j \ge 0$ on nonnegative populations, $F_j(0) = 0$,
$F_j$ unbounded above on nonnegative populations, and $R_j(x) \to -\infty$ as
$\|x\| \to \infty$ within nonnegative populations. Suppose further that for reals
$r_{\min} > 0$ and $r_{\max}$, every resource $j$ satisfies
$r_{\min} \le \liminf |R_j(x)| / |R_1(x)| \le r_{\max}$ along the same limit
(an extended-real liminf; no eventual upper bound on the ratio is imposed). Let
$c \ne 0$ satisfy $\sum_i c_i b_{ij} = 0$ for every resource $j$, and suppose
$K = \left|\sum_i c_i (\alpha_i + \sigma_{ii}/2)\right| > 0$. For each initial
population $x_0$ with positive entries, let $X(x_0)$ be a global positive solution of
equation (4.3) with $g_i \equiv 1$ in logarithmic integral form, with continuous
adapted paths and locally integrable drift. Replace $c$ by $-c$ if needed so that
$\sum_i c_i (\alpha_i + \sigma_{ii}/2) = K$, and let $S$ be the sum of its positive
coordinates. Then $S > 0$, $K / S > 0$, and for each such $x_0$, almost surely
$\limsup_{t \to \infty} \ln(\min_i X_i(t)) / t \le -K / S$, an extended-real limsup
that may equal $-\infty$. No fixed extinct species is selected. This statement
concerns those solutions and does not assert their existence or uniqueness.

## Sources

- A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic environments", Journal of Mathematical Biology 80 (2020), 1323–1351, https://doi.org/10.1007/s00285-019-01464-y; arXiv:1810.00954v2, Definition 3.1, equation (4.3), Theorem 4.1, and Appendix A, Theorem A.1.
