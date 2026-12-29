# Clipped threshold loss for Mahalanobis learning

Let $r\ge0$ be the squared distance between two observations and let $a\in\{0,1\}$ indicate whether their labels agree.
For $\lambda\ge0$ and thresholds $0\le U<L$, the loss used in the distance lower bound is

$$
\phi^\lambda_{L,U}(r,a)=
\begin{cases}
\min\{1,\lambda\max\{r-U,0\}\},&a=1,\\
\min\{1,\lambda\max\{L-r,0\}\},&a=0.
\end{cases}
$$

## Depends on

- [Mahalanobis weightings of unit spectral norm](mahalanobis-weighting-metrics.md)
- [Distance-based risk for Mahalanobis learning](mahalanobis-distance-risk.md): the pair label and the loss arguments.

## Proof depends on

None.

## Sources

- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf), Advances in Neural Information Processing Systems 28 (2015), §2, equation (1), pp. 2–3; §3, Theorem 2, p. 4, for the parameter range.
