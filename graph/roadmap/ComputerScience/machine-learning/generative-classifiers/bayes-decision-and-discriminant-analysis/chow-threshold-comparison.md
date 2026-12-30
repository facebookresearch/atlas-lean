# Chow's error and rejection probabilities at two thresholds

Let $X$ and $Y$ be random elements on a common probability space. Let $X$ take values in a measurable space $\mathcal X$ and $Y$ in the discrete set $\{1,\ldots,K\}$ for an integer $K\ge 1$. Fix a regular conditional distribution of $Y$ given $X$ with measurable probabilities $p_k(x)=\mathbb P(Y=k\mid X=x)$. Let the measurable posterior maximum be $M(x)=\max_{1\le k\le K}p_k(x)$ and take $h(x)$ to be the measurable choice of the least index attaining this maximum.

Put $Z=1-M(X)$. At threshold $t\in[0,1-1/K]$, Chow's rule reports $h(X)$ when $Z\le t$ and rejects when $Z>t$. Denote the unconditional probability of an accepted error by $E(t)$ and the rejection probability by $R(t)$.

$$
E(t)=\mathbb P(h(X)\ne Y,\ Z\le t),\qquad R(t)=\mathbb P(Z>t).
$$

For every $0\le a\le b\le 1-1/K$,

$$
R(b)\le R(a),\qquad E(a)\le E(b).
$$

If $R(b)=R(a)$, then $E(b)=E(a)$, even when $a < b$. For $K=1$, the only possible pair is $a=b=0$ and $R(0)=E(0)=0$.

## Expansion

Formalize the two inclusions of events and the case in which the newly accepted set has probability zero. Include the single-label case.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)

## Proof depends on

- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Removing a subset of finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/finite-measure-difference.md)

## Sources

- The monotonicity and bounds are derived here. The prediction and rejection conventions are those of [Chow's posterior threshold rule](chow-posterior-threshold.md).
