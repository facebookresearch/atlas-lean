# Regret of Exp3 with non-increasing learning rates

Let $k \ge 2$ be a number of arms, $n \ge 1$ a horizon and $x \in [0, 1]^{n \times k}$ the reward table of an
[oblivious adversarial bandit](../oblivious-adversarial-bandits.md). For every non-increasing sequence
$(\eta_t)_{t \ge 1}$ of positive reals, [Exp3 with the learning rates $(\eta_t)$](exp3-with-time-varying-learning-rates.md)
has [regret](../oblivious-adversarial-bandits.md)

$$
R_n \le \frac{k}{2} \sum_{t=1}^{n} \eta_t + \frac{\ln k}{\eta_n}
$$

on $x$, where $\ln$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md). In particular, with the rates
$\eta_t = \sqrt{\ln k / (t k)}$, which do not depend on the horizon,

$$
R_n \le 2 \sqrt{n k \ln k}
$$

for every $n \ge 1$, where $\sqrt{\cdot}$ is the
[real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md); and the
constant rate $\eta_t = \sqrt{2 \ln k / (n k)}$ gives the bound $\sqrt{2 n k \ln k}$ of
[Regret of Exp3 for adversarial bandits](../regret-of-exp3-for-adversarial-bandits.md). The source allows the adversary
to adapt its losses to the past plays; the statement takes a reward table fixed before play, a special case.

## Depends on

- [Oblivious adversarial bandits](../oblivious-adversarial-bandits.md)
- [Exp3 with time-varying learning rates](exp3-with-time-varying-learning-rates.md)
- [Regret of Exp3 for adversarial bandits](../regret-of-exp3-for-adversarial-bandits.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Exp3 with time-varying learning rates](exp3-with-time-varying-learning-rates.md)
- [Action law of a policy on a reward table](action-law.md)
- [Importance weighting is unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md)
- [Linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Sum mul log div nonneg eq zero iff](../../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/sum-mul-log-div-nonneg-eq-zero-iff.md)
- [Mean value theorem for real functions](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Partial sums of inverse square roots](../../../../online-learning-and-boosting/anytime-online-gradient-descent/ogd-inv-sqrt-sum-le.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 3.1, Theorem 3.1, bounds (3.3) and (3.2), p. 24, and its proof, pp. 24–27, which shows the bound (3.4) for every non-increasing sequence of parameters; the proof uses $\ln x \le x - 1$, $e^{-x} - 1 + x \le x^2/2$ for $x \ge 0$, the unbiasedness of the loss estimates, the nonnegativity of the Kullback–Leibler divergence and $\sum_{t=1}^{n} 1/\sqrt{t} \le 2\sqrt{n}$. The adversarial bandit problem takes $k \ge 2$ arms (Chapter 1, p. 6); the same protocol mentions a horizon $n \ge k$ that the forecaster may know, which the proof of (3.4) does not use, and the statement takes every $n \ge 1$.
