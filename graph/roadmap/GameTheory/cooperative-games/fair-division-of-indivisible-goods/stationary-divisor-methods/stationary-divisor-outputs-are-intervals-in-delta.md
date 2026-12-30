# Outputs of stationary divisor methods form intervals in δ

Let $(p, H)$ be an apportionment instance and $0 \le \delta_1 < \delta_2 \le 1$. If $x \in f(p, H; \delta_1) \cap f(p, H; \delta_2)$, then $x \in f(p, H; \delta)$ for every $\delta \in [\delta_1, \delta_2]$. Consequently the breaking points of $(p, H)$ are finitely many, and each maximum in their definition is attained.

## Proof sketch

For $x_i \ge 0$, $x_i \in [\![\lambda p_i]\!]_\delta$ holds exactly when $x_i - 1 + \delta \le \lambda p_i \le x_i + \delta$. Take multipliers $\lambda_1, \lambda_2$ for $x$ at $\delta_1, \delta_2$ and set $\lambda = \lambda_1 + \frac{\delta - \delta_1}{\delta_2 - \delta_1}(\lambda_2 - \lambda_1)$; both inequalities are preserved under this convex combination. For the consequence: there are finitely many $x \in \{0, 1, \dots\}^n$ with $\sum_i x_i = H$, the set of $\delta$ with $x \in f(p, H; \delta)$ is an interval for each of them, and $f(p, H; \cdot)$ is constant between consecutive endpoints of these finitely many intervals.

## Depends on

- [Apportionment instance](apportionment-instance.md)
- [δ-divisor method](delta-divisor-method.md)
- [Breaking points](breaking-points.md)

## Proof depends on

- [δ-rounding](delta-rounding.md)

The statement is Observation 1 of the source, whose proof takes the convex combination above; the consequence follows from it as in the sketch.

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>. Observation 1 and its proof.
