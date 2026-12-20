# High-probability sample complexity of learning a discrete distribution

This node collects the high-probability sample-complexity clauses for learning a distribution $p$ on a
$k$-element set from $n$ independent samples in total variation. The expectation bound for the empirical
distribution, $\mathbb{E}\, d_{TV}(\hat p_n, p) \le \tfrac12 \sqrt{k/n}$ for $n \ge 1$, is a separate result and is not part of
this node.

## Proof depends on

- [High-probability total variation bound for the empirical distribution](empirical-distribution-tv-upper-bound.md)

## Expansion


The [empirical distribution upper bound](empirical-distribution-tv-upper-bound.md) gives an explicit sample threshold by combining the expectation bound with McDiarmid's inequality. The matching lower bound for $k \ge 2$ and sufficiently small $\varepsilon$ and $\delta$ remains: the $k/\varepsilon^2$ term via Assouad's lemma and the $\ln(1/\delta)/\varepsilon^2$ term via coin-bias estimation both need explicit constants.

## Sources

- C. L. Canonne, *A short note on learning discrete distributions*, arXiv:2002.11457, Theorem 1 and its
  proof (upper bound via the empirical distribution; lower bound via Assouad's lemma and coin-bias
  estimation). <https://arxiv.org/abs/2002.11457>
