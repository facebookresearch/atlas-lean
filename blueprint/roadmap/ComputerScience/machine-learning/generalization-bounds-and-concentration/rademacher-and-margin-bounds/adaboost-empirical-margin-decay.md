# Exponential decay of AdaBoost's empirical margin distribution

Run AdaBoost for $T$ rounds on a sample $((x_i, y_i))_{i \le m}$ with $y_i \in \{\pm 1\}$ and any deterministic weak learner, with weighted errors $\varepsilon_t$ and vote weights $w_t = \frac12\ln\frac{1-\varepsilon_t}{\varepsilon_t}$, and let $f = \sum_{t<T} w_t h_t / \sum_{t<T} w_t$ be the normalized score (if some round has $\varepsilon_t = 0$, $f$ is that round's hypothesis, and every point has margin $1$). If every $\varepsilon_t \le \frac12 - \gamma$ with $0 < \gamma < \frac12$, then for every $\rho \in [0, 2\gamma]$

$$
\frac{1}{m}\#\{i : y_i f(x_i) \le \rho\} \le \Big((1-2\gamma)^{1-\rho}(1+2\gamma)^{1+\rho}\Big)^{T/2},
$$

and if $\rho < \gamma$, then $(1-2\gamma)^{1-\rho}(1+2\gamma)^{1+\rho} < 1$, so the fraction of training margins at most $\rho$ decreases exponentially in $T$.

## Expansion

Statement prerequisites:

- [AdaBoost's training margins](../../online-learning-and-boosting/adaboost/margin-err-le.md)
- [The training margin error](../../online-learning-and-boosting/adaboost/margin-err.md)
- [The weak-learning assumption](../../online-learning-and-boosting/adaboost/weak-learner.md)

## Sources

- R. E. Schapire, Y. Freund, P. Bartlett and W. S. Lee, "Boosting the Margin: A New Explanation for the Effectiveness of Voting Methods", The Annals of Statistics, 1998.
- M. Mohri, A. Rostamizadeh and A. Talwalkar, "Foundations of Machine Learning", 2nd edition, MIT Press, 2018, Theorem 7.7 and (7.18).
