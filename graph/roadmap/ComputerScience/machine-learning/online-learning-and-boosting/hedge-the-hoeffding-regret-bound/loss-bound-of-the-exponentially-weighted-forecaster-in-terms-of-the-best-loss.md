# Loss bound of the exponentially weighted average forecaster in terms of the best expert's loss

Let $N \ge 1$ be a number of experts, let $\mathcal{D}$ be a convex subset of a real vector space and let
$\ell : \mathcal{D} \times \mathcal{Y} \to [0, 1]$ be a loss function that is convex in its first argument:
$\ell(\lambda p + (1 - \lambda) q, y) \le \lambda \ell(p, y) + (1 - \lambda) \ell(q, y)$ for all $p, q \in \mathcal{D}$,
$y \in \mathcal{Y}$ and $\lambda \in [0, 1]$. Let $\eta > 0$ and run the
[exponentially weighted average forecaster](exponentially-weighted-average-forecaster.md) with the constant rate $\eta$.
Then for every $n \ge 1$, all expert predictions and all outcomes $y_1, \dots, y_n \in \mathcal{Y}$,

$$
\hat L_n \le \frac{\eta L^*_n + \ln N}{1 - e^{-\eta}}, \qquad L^*_n = \min_{i = 1, \dots, N} L_{i,n},
$$

where $\ln$ is the
[real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md) and
$e^{x}$ the
[exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-exponential-power-series.md).

## Depends on

- [Exponentially weighted average forecaster with time-varying learning rates](exponentially-weighted-average-forecaster.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-exponential-power-series.md)

## Proof depends on

- [Exponentially weighted average forecaster with time-varying learning rates](exponentially-weighted-average-forecaster.md)
- [Mgf le exp of nonneg of le](../../../../Probability/not-yet-classified/part-17/bounded-mgf/mgf-le-exp-of-nonneg-of-le.md)
- [Finite Jensen inequality for concave functions](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-exponential-power-series.md)

## Sources

- N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006, doi:10.1017/CBO9780511546921, Section 2.4, Theorem 2.4, p. 21, with its proof, p. 22, which modifies the proof of Theorem 2.2 (pp. 16–17) by bounding $\ln \mathbb{E}\, e^{-\eta X} \le (e^{-\eta} - 1)\, \mathbb{E} X$ for a random variable $X$ with values in $[0, 1]$.
