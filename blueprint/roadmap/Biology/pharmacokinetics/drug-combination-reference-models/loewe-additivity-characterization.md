# Loewe additivity and the combination index

Let $S \subseteq [0, 1]$ be a set of effects
and, for each agent $j$, let $f_j$ be strictly increasing on a dose domain
$D_j \subseteq [0, \infty)$, with $X_j(y) \in D_j$, $X_j(y) > 0$ and $f_j(X_j(y)) = y$ for every
$y \in S$. Let the doses $x_0, x_1$ be nonnegative and not both zero. Then $X_j(y)$ is the unique
dose in $D_j$ with effect $y$; the unit isobole $\{u, v \ge 0 : u / X_0(y) + v / X_1(y) = 1\}$ is
the segment from $(X_0(y), 0)$ to $(0, X_1(y))$; the combination index decreases strictly on $S$;
and if it equals one at $y_L \in S$, then at $y_c \in S$ it equals, is less than, or is greater than
one exactly when $y_c = y_L$, $y_c > y_L$, or $y_c < y_L$.

For Hill curves with $0 \le E_{\min,j} < E_{\mathrm{upper},j} \le 1$, $m_j > 0$ and $h_j > 0$, the
shared interior range $S = (\max_j E_{\min,j}, \min_j E_{\mathrm{upper},j})$ lies in $[0, 1]$;
positive doses attain exactly the interior range $(E_{\min,j}, E_{\mathrm{upper},j})$; and on $S$
the combination index is
$\sum_j (x_j / m_j) ((y - E_{\min,j}) / (E_{\mathrm{upper},j} - y))^{-1/h_j}$, so a reference effect
with index one satisfies the negative-power reference equation. The Hill curve, its inverse, its
monotonicity and the identical-agents case are `response`, `inverseConcentration`,
`response_strictMonoOn`, `response_inverseConcentration`, `response_eq` and
`loewe_additivity_consistency_condition`.

## Sources

- B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex dose-response landscapes using an interaction potency model", Computational and Structural Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (2)–(7), (10) and (11), https://doi.org/10.1016/j.csbj.2015.09.001; S. Loewe, "The problem of synergism and antagonism of combined drugs", Arzneimittelforschung 3 (1953), 285–290.
