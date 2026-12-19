# Blackwell's formula for the entropy rate of a hidden Markov process

The entropy rate of a function of a finite Markov chain equals the average, under the invariant law of the prediction filter, of the conditional entropy of the next observation given the filter.

**Theorem (Blackwell's entropy formula).** Let $(X_n)_{n\in\mathbb Z}$ be a stationary ergodic Markov chain on a finite set $S$ with transition matrix $Q$, let $f:S\to\mathcal Y$ be a map onto a finite alphabet, and $Y_n=f(X_n)$. Let $w_n\in\Delta(S)$ be the prediction filter $w_n(s)=P(X_n=s\mid Y_{n-1},Y_{n-2},\dots)$. Then $(w_n)$ is a stationary Markov process on the simplex with some stationary law $\mathsf Q$ (Blackwell's measure), and the entropy rate of $(Y_n)$ is

$$
H(Y)=\int_{\Delta(S)}\Big(-\sum_{y\in\mathcal Y}r(y\mid w)\log r(y\mid w)\Big)\,\mathsf Q(dw),\qquad r(y\mid w)=\sum_{s:\,f(s)=y}w(s),
$$

with $H(Y)=\lim_n H(Y_n\mid Y_{n-1},\dots,Y_1)$.

## Expansion

By stationarity, $H(Y)=H(Y_0\mid Y_{-1},Y_{-2},\dots)$, and the conditional law of $Y_0$ given the infinite past is $r(\cdot\mid w_0)$, so the entropy rate is the expectation of the entropy of $r(\cdot\mid w_0)$; the filter update map shows that $(w_n)$ is Markov. A good expansion adds pages for the entropy rate of stationary processes, the infinite-past filter and the Markov property of the filter process.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Sources

- Y. Ephraim, N. Merhav, *Hidden Markov processes*, IEEE Transactions on Information Theory 48(6):1518-1569, 2002. Section on the entropy rate (Blackwell's representation). <https://doi.org/10.1109/TIT.2002.1003838>
- D. Blackwell, *The entropy of functions of finite-state Markov chains*, Transactions of the First Prague Conference on Information Theory, Statistical Decision Functions and Random Processes, pp. 13-20, 1957. Main theorem.
