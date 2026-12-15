# Loss bound of the Fixed-share algorithm against the best $k$-partition

Let $n \ge 2$ be a number of experts, let $L : [0, 1] \times [0, 1] \to [0, \infty)$ be a loss function with finite
values and $\mathrm{pred}$ a prediction function, and let $c > 0$ and $\eta > 0$ be constants for which $L$ and
$\mathrm{pred}$ are [$(c, \eta)$-realizable](c-eta-realizable-loss-and-prediction-function.md). Let $0 < \alpha < 1$,
and let $A$ be the [Fixed-share algorithm](fixed-share-algorithm.md) with the parameters $\eta$, $c$ and $\alpha$
and the prediction function $\mathrm{pred}$. Let $S$ be any sequence of examples of length $\ell$, with expert
predictions in $[0, 1]^n$ and outcomes in $[0, 1]$. Then for every
[$k$-partition](k-partition-of-a-trial-sequence.md) $\mathcal{P}_{\ell,n,k,\mathbf{t},\mathbf{e}}(S)$ of $S$, the loss
of the algorithm satisfies

$$
L(S, A) \le c \ln n + c\eta L(\mathcal{P}_{\ell,n,k,\mathbf{t},\mathbf{e}}(S)) + c(\ell - k - 1)\ln\frac{1}{1 - \alpha}
  + ck\Big[\ln\frac{1}{\alpha} + \ln(n - 1)\Big],
$$

where $\ln$ is the
[real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md).
The source takes $0 \le \alpha \le 1$ and a loss function with values in $[0, \infty]$; the statement takes
$0 < \alpha < 1$ and finite values, a special case.

## Depends on

- [The Fixed-share algorithm](fixed-share-algorithm.md)
- [$(c, \eta)$-realizable loss and prediction function](c-eta-realizable-loss-and-prediction-function.md)
- [$k$-partitions of a trial sequence and their loss](k-partition-of-a-trial-sequence.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [The Fixed-share algorithm](fixed-share-algorithm.md)
- [$(c, \eta)$-realizable loss and prediction function](c-eta-realizable-loss-and-prediction-function.md)
- [$k$-partitions of a trial sequence and their loss](k-partition-of-a-trial-sequence.md)
- [Hedge weight update](update.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Sources

- M. Herbster and M. K. Warmuth, "Tracking the Best Expert", Machine Learning 32(2) (1998), 151–178, Section 5, Theorem 1, inequality (15), p. 161, for the Fixed-share algorithm of Figure 1 (p. 156). <https://doi.org/10.1023/A:1007424614876>
