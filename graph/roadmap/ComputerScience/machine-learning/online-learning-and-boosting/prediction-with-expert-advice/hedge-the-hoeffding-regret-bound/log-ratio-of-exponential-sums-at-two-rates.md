# Log-ratio of exponential sums at two rates

Let $N \ge 2$, let $\alpha$ and $\beta$ be reals with $0 < \alpha \le \beta$, and let $d_1, \dots, d_N \ge 0$ be reals with
$\sum_{i=1}^{N} e^{-\alpha d_i} \ge 1$. Then

$$
\ln \frac{\sum_{i=1}^{N} e^{-\alpha d_i}}{\sum_{j=1}^{N} e^{-\beta d_j}} \le \frac{\beta - \alpha}{\alpha} \ln N,
$$

where $\ln$ is the
[real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) and
$e^{x}$ the
[exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md).
The source allows $\alpha = 0$, where the right side is not defined; the statement takes $\alpha > 0$.

## Depends on

- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Finite Jensen inequality for concave functions](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [Sum mul log div nonneg eq zero iff](../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/sum-mul-log-div-nonneg-eq-zero-iff.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Sources

- N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006, doi:10.1017/CBO9780511546921, Section 2.3, Lemma 2.3 and its proof, p. 18, which takes $N \ge 2$, $\beta \ge \alpha \ge 0$ and $d_1, \dots, d_N \ge 0$ with $\sum_i e^{-\alpha d_i} \ge 1$.
