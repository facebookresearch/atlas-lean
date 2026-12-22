# Regret of the exponentially weighted average forecaster tuned to the best expert's loss

Let $N \ge 2$ be a number of experts, let $\mathcal{D}$ be a convex subset of a real vector space and let
$\ell : \mathcal{D} \times \mathcal{Y} \to [0, 1]$ be a loss function that is convex in its first argument:
$\ell(\lambda p + (1 - \lambda) q, y) \le \lambda \ell(p, y) + (1 - \lambda) \ell(q, y)$ for all $p, q \in \mathcal{D}$,
$y \in \mathcal{Y}$ and $\lambda \in [0, 1]$. Let $n \ge 1$, and take expert predictions and outcomes
$y_1, \dots, y_n \in \mathcal{Y}$ for which the best expert's loss $L^*_n = \min_{i = 1, \dots, N} L_{i,n}$ is positive.
Run the [exponentially weighted average forecaster](exponentially-weighted-average-forecaster.md) with the constant
rate $\eta = \ln\big(1 + \sqrt{2 \ln N / L^*_n}\big)$, chosen in advance from $L^*_n$. Then

$$
\hat L_n - L^*_n \le \sqrt{2 L^*_n \ln N} + \ln N,
$$

where $\ln$ is the
[real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) and
$\sqrt{\cdot}$ the
[real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).
The source states the result without restricting $N$; for $N = 1$ the prescribed rate is $0$, outside the range
$\eta > 0$ of the
[loss bound in terms of the best expert's loss](loss-bound-of-the-exponentially-weighted-forecaster-in-terms-of-the-best-loss.md)
on which its proof rests, so the statement takes $N \ge 2$.

## Depends on

- [Exponentially weighted average forecaster with time-varying learning rates](exponentially-weighted-average-forecaster.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Loss bound of the exponentially weighted average forecaster in terms of the best expert's loss](loss-bound-of-the-exponentially-weighted-forecaster-in-terms-of-the-best-loss.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006, doi:10.1017/CBO9780511546921, Section 2.4, Corollary 2.4 and its proof, p. 21, which uses Theorem 2.4 (p. 21) and $(e^{\eta} - e^{-\eta})/2 \ge \eta$ for $\eta \ge 0$.
