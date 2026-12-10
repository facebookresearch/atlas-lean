# Exponential decay of AdaBoost's empirical margin distribution

Run AdaBoost for $T \ge 0$ rounds on a sample $((x_i, y_i))_{i=1}^{m}$ with $m \ge 1$ and $y_i \in \{\pm 1\}$, using any deterministic learner that maps each weighting of the sample to the predictions of a hypothesis on it. Let $\varepsilon_t$ be the weighted errors and $w_t = \frac12\ln\frac{1-\varepsilon_t}{\varepsilon_t}$ the vote weights. If some round $t < T$ has $\varepsilon_t = 0$, let $f$ be the hypothesis of the first such round; otherwise let $f = \sum_{t<T} w_t h_t / \sum_{t<T} w_t$, with $f = 0$ when $T = 0$ (the convention $0/0 = 0$). Let $0 < \gamma < \frac12$, and suppose $\varepsilon_t \le \frac12 - \gamma$ for every round $t < T$ up to and including the first round with $\varepsilon_t = 0$. Then for every $\rho \in [0, 2\gamma]$

$$
\frac{1}{m}\#\{i : y_i f(x_i) \le \rho\} \le \Big((1-2\gamma)^{1-\rho}(1+2\gamma)^{1+\rho}\Big)^{T/2},
$$

if $0 \le \rho < \gamma$, then $(1-2\gamma)^{1-\rho}(1+2\gamma)^{1+\rho} < 1$, so the fraction of training margins at most $\rho$ decreases exponentially in $T$; and if some round $t < T$ has $\varepsilon_t = 0$, then $y_i f(x_i) = 1$ for every $i$.

## Expansion

Statement prerequisites:

- [AdaBoost's training margins](../../online-learning-and-boosting/adaboost/margin-err-le.md)
- [The training margin error](../../online-learning-and-boosting/adaboost/margin-err.md)

## Sources

- R. E. Schapire, Y. Freund, P. Bartlett and W. S. Lee, "Boosting the Margin: A New Explanation for the Effectiveness of Voting Methods", The Annals of Statistics 26(5) (1998), 1651–1686, Theorem 5 and the bound that follows it for $\varepsilon_t \le \frac12 - \gamma$. The source does not prove the clauses about a round with zero weighted error or about $T = 0$: they follow from the conventions of the stopped vote $f$.
- M. Mohri, A. Rostamizadeh and A. Talwalkar, "Foundations of Machine Learning", 2nd edition, MIT Press, 2018, Theorem 7.7 and (7.18).
