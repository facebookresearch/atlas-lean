# Exponentially weighted average forecaster with time-varying learning rates

Let $\mathcal{D}$ be a [convex](../../../../../Geometry/convex-geometry/convex-set.md) subset of a real vector space,
the decision space, let $\mathcal{Y}$ be a set, the outcome space, let $\ell : \mathcal{D} \times \mathcal{Y} \to [0, \infty)$
be a loss function and let $N \ge 1$ be a number of experts. Prediction with expert advice runs in rounds
$t = 1, 2, \dots$: each expert $i$ announces a prediction $f_{i,t} \in \mathcal{D}$, the forecaster then chooses its own
prediction $\hat p_t \in \mathcal{D}$, and the outcome $y_t \in \mathcal{Y}$ is revealed, so that the forecaster loses
$\ell(\hat p_t, y_t)$ and expert $i$ loses $\ell(f_{i,t}, y_t)$. After $n$ rounds the cumulative loss of expert $i$ is
$L_{i,n} = \sum_{t=1}^{n} \ell(f_{i,t}, y_t)$, with $L_{i,0} = 0$, and that of the forecaster is
$\hat L_n = \sum_{t=1}^{n} \ell(\hat p_t, y_t)$.

Given positive learning rates $\eta_1, \eta_2, \dots$, the exponentially weighted average forecaster predicts, on each
round $t$, the weighted mean of the experts' predictions

$$
\hat p_t = \frac{\sum_{i=1}^{N} w_{i,t-1} f_{i,t}}{\sum_{j=1}^{N} w_{j,t-1}}, \qquad w_{i,t-1} = e^{-\eta_t L_{i,t-1}},
$$

where $e^{x}$ is the
[exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md).
The prediction $\hat p_t$ is a convex combination of points of $\mathcal{D}$, so it lies in $\mathcal{D}$. With a constant
rate, $\eta_t = \eta$ for every $t$, this is the exponentially weighted average forecaster with parameter $\eta$.

## Depends on

- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

None.

## Sources

- N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006, doi:10.1017/CBO9780511546921, Chapter 2: the protocol of prediction with expert advice, with a convex decision space and a nonnegative loss, and the cumulative losses $L_{i,n}$ and $\hat L_n$ (pp. 7–8); weighted average prediction (Section 2.1, p. 9); the exponentially weighted average forecaster with a positive parameter $\eta$ (p. 14); and its version with a time-varying parameter $\eta_t$ (Section 2.3, pp. 17–18).
