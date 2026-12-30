# Monotonicity of Chow's error-reject tradeoff

Let $X$ take values in a measurable space $\mathcal X$ and $Y$ in the discrete label set $\{1,\ldots,K\}$, where $K\ge 1$ is an integer. Fix their joint probability law and a regular conditional distribution of $Y$ given $X$ with measurable label probabilities $p_k(x)=\mathbb P(Y=k\mid X=x)$. Let $M(x)=\max_{1\le k\le K}p_k(x)$ be the measurable posterior maximum and $h(x)$ the least maximizing label, chosen measurably. Set $Z=1-M(X)$.

At each threshold $t\in[0,1-1/K]$, Chow's rule accepts equality, reporting $h(X)$ when $Z\le t$. Its error and rejection curves are

$$
E(t)=\mathbb P(h(X)\ne Y,\ Z\le t),\qquad R(t)=\mathbb P(Z>t).
$$

For $0\le a\le b\le 1-1/K$, the rejection probability cannot increase and the unconditional probability of an accepted error cannot decrease:

$$
R(b)\le R(a),\qquad E(a)\le E(b).
$$

If $R(b)=R(a)$ then $E(b)=E(a)$. If $R(b)<R(a)$, the extra error per unit of rejection avoided satisfies

$$
a<\frac{E(b)-E(a)}{R(a)-R(b)}\le b.
$$

For $K=1$ only $a=b=0$ is possible, and $R(0)=E(0)=0$.

## Expansion

Formalize the comparison of two thresholds, including the case of unchanged rejection and the strict lower bound when rejection falls.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)
- [Recovering Chow's error probability from the rejection curve](chow-error-from-rejection.md)

## Proof depends on

- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- The monotonicity and bounds are derived here. The prediction and rejection conventions are those of [Chow's posterior threshold rule](chow-posterior-threshold.md).
