# Regret of the exponentially weighted average forecaster with rates $\sqrt{8 \ln N / t}$

Let $N \ge 2$ be a number of experts, let $\mathcal{D}$ be a convex subset of a real vector space and let
$\ell : \mathcal{D} \times \mathcal{Y} \to [0, 1]$ be a loss function that is convex in its first argument:
$\ell(\lambda p + (1 - \lambda) q, y) \le \lambda \ell(p, y) + (1 - \lambda) \ell(q, y)$ for all $p, q \in \mathcal{D}$,
$y \in \mathcal{Y}$ and $\lambda \in [0, 1]$. Run the
[exponentially weighted average forecaster](exponentially-weighted-average-forecaster.md) with the learning rates
$\eta_t = \sqrt{8 \ln N / t}$. Then for every $n \ge 1$, all expert predictions and all outcomes
$y_1, \dots, y_n \in \mathcal{Y}$,

$$
\hat L_n - \min_{i = 1, \dots, N} L_{i,n} \le 2 \sqrt{\frac{n}{2} \ln N} + \sqrt{\frac{\ln N}{8}},
$$

where $\ln$ is the
[real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) and
$\sqrt{\cdot}$ the
[real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).
The source states the theorem for every number of experts; for $N = 1$ the rates are $0$, outside the positive rates of
the forecaster, so the statement takes $N \ge 2$.

## Depends on

- [Exponentially weighted average forecaster with time-varying learning rates](exponentially-weighted-average-forecaster.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Exponentially weighted average forecaster with time-varying learning rates](exponentially-weighted-average-forecaster.md)
- [Log-ratio of exponential sums at two rates](log-ratio-of-exponential-sums-at-two-rates.md)
- [A round costs weight in proportion to the algorithm's loss, up to $\eta^2 / 8$](total-update-le-hoeffding.md)
- [Finite Jensen inequality for concave functions](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [Partial sums of inverse square roots](../../anytime-online-gradient-descent/ogd-inv-sqrt-sum-le.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006, doi:10.1017/CBO9780511546921, Section 2.3, Theorem 2.3, p. 17, with its proof, pp. 18–20, which uses Lemma 2.3 (p. 18), Hoeffding's lemma (Lemma 2.2, p. 16), the convexity of the loss and $\sum_{t=1}^{n} 1/\sqrt{t} \le 2\sqrt{n}$.
