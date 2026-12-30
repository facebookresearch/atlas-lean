# Additional error per rejection avoided by Chow's rule

Let $(X,Y)$ have a probability law on a measurable input space $\mathcal X$ times the discrete label set $\{1,\ldots,K\}$, where $K\ge 1$ is an integer. Fix a regular conditional distribution of $Y$ given $X$ with measurable label probabilities $p_k(x)=\mathbb P(Y=k\mid X=x)$. Let $h(x)$ be the least label attaining the posterior maximum, chosen measurably, and put $Z=1-\max_{1\le k\le K}p_k(X)$.

For $0\le t\le 1-1/K$, Chow's rule accepts at equality. It reports $h(X)$ on $Z\le t$ and rejects on $Z>t$. Write $E(t)=\mathbb P(h(X)\ne Y,\ Z\le t)$ for the unconditional probability of an accepted error and $R(t)=\mathbb P(Z>t)$ for the rejection probability.

Suppose $0\le a\le b\le 1-1/K$ and $R(b) < R(a)$. The increase in error probability per unit decrease in rejection probability satisfies

$$
a < \frac{E(b)-E(a)}{R(a)-R(b)}\le b.
$$

The hypothesis of a strict decrease excludes $a=b$ and hence excludes $K=1$.

## Expansion

Formalize the bounds for the newly accepted interval $(a,b]$, allowing atoms at both endpoints. Retain the strict lower bound and the weak upper bound.

## Depends on

- [Chow's error and rejection probabilities at two thresholds](chow-threshold-comparison.md)
- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)

## Proof depends on

- [Recovering Chow's error from the rejection curve by Stieltjes integration](chow-error-stieltjes-integral.md)
- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- The monotonicity and bounds are derived here. The prediction and rejection conventions are those of [Chow's posterior threshold rule](chow-posterior-threshold.md).
