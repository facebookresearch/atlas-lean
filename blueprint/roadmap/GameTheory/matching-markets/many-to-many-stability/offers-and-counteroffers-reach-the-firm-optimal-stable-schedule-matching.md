# Offers and counteroffers reach the firm-optimal stable schedule matching

In a market of [stable schedule matchings](stable-schedule-matchings.md), let $\hat X$ be the stable matching obtained in [stable schedule matchings exist](stable-schedule-matchings-exist.md) as the limit of firm offers and worker counteroffers. Then every stable matching $X$ satisfies

$$\hat X \succeq_F X \qquad \text{and} \qquad X \succeq_W \hat X.$$

So $\hat X$ is the best stable matching for every firm and the worst for every worker.

## Depends on

- [Stable schedule matchings exist](stable-schedule-matchings-exist.md)

## Proof depends on

- [Stable schedule matchings absorb preferred acceptable matchings](stable-schedule-matchings-absorb-preferred-acceptable-matchings.md)
- [Firms and workers have opposed interests over stable schedule matchings](firms-and-workers-have-opposed-interests-over-stable-schedule-matchings.md)
- [Persistent schedule choice functions are subadditive and stationary](persistent-schedule-choice-functions-are-subadditive-and-stationary.md)

Use the sequences $B^k, X^k = C_F(B^k), Y^k = C_W(X^k)$ of the existence proof, with limit $\hat B$; by continuity of $C_F$, $\hat X = C_F(\hat B)$. Let $X$ be stable.

*Firms prefer what they can choose from a larger set.* If $B' \ge X$, then for every firm, by stationarity,

$$C_f(C_f(b'(f)) \vee x(f)) = C_f(b'(f) \vee x(f)) = C_f(b'(f)),$$

so $C_F(B') \succeq_F X$.

*$B^k \ge X$ for every $k$.* This holds for $k = 0$. Suppose $B^k \ge X$ but $b^{k+1}(fw) < x(fw)$ for some pair. By the recursion rule, $y^k(fw) = b^{k+1}(fw) < x^k(fw)$, so $y^k(fw) < x(fw)$ and $y^k(fw) < x^k(fw)$. By the first step $X^k \succeq_F X$, so the absorption result gives $C_W(X \vee X^k) = X$. As $X \vee X^k \ge X^k$, persistence of the workers gives

$$Y^k = C_W(X^k) \ge C_W(X \vee X^k) \wedge X^k = X \wedge X^k,$$

so $y^k(fw) \ge \min(x(fw), x^k(fw))$, a contradiction.

*Conclusion.* Since $B^k \ge X$ for all $k$, $\hat B \ge X$, and the first step gives $\hat X = C_F(\hat B) \succeq_F X$. Polarity then gives $X \succeq_W \hat X$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.2, Theorem 2 (optimality) and its proof; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
