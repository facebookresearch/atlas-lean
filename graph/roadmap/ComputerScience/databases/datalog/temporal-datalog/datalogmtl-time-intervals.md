# Time intervals and metric ranges in real-time datalogMTL

An interval for a data fact is a nonempty subset of the real line specified by a
lower and an upper bound. Each finite bound is a [dyadic rational](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/dyadic-rationals.md)
written in binary and may be included or excluded independently. The lower bound
may instead be $-\infty$ and the upper bound $+\infty$; neither infinity is a time
point. Equal finite bounds $a$ are allowed only for the singleton $[a,a]$.

A *metric range* is such an interval with nonnegative bounds. It specifies
elapsed times, not absolute dates. The range includes delay zero exactly when its
lower bound is zero and closed.

## Depends on

- [Dyadic rationals](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/dyadic-rationals.md)

## Proof depends on

None.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 (not read; unverified).
