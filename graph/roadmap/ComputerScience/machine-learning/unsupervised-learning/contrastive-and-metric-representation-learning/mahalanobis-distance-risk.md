# Distance-based risk for Mahalanobis learning

Let $P$ be a distribution on $\mathbb R^D\times\{0,1\}$, $D\ge1$, and let $M\in\mathcal M$ be a unit spectral norm weighting.
For independent observations $Z=(X,Y)$ and $Z'=(X',Y')$ with law $P$, the pair label is $a=\mathbf 1\{Y=Y'\}$.
A loss $\phi^\lambda$ takes a nonnegative squared distance and a pair label to a real cost. Its distance-based risk, when the expectation exists, is

$$
R_\phi(M)=\mathbb E\,\phi^\lambda(\rho_M(X,X'),a).
$$

For $m\ge1$, take $2m$ independent observations $(X_j,Y_j)$ from $P$ and pair consecutive observations without reuse. The empirical risk is

$$
\widehat R_\phi(M)=\frac1m\sum_{i=1}^m
\phi^\lambda\!\left(\rho_M(X_{2i-1},X_{2i}),\mathbf 1\{Y_{2i-1}=Y_{2i}\}\right).
$$

In the Lipschitz setting, $\lambda\ge0$ bounds the change in cost per unit change in squared distance for each fixed label. Both risks use the loss itself, without subtracting its value at zero.

## Depends on

- [Mahalanobis weightings of unit spectral norm](mahalanobis-weighting-metrics.md)
- [Pair](../../supervised-learning/pairwise-metric-learning/pair.md): positive for equal labels.
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

None.

## Sources

- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf), Advances in Neural Information Processing Systems 28 (2015), §2, p. 2 (population loss), and §3, p. 3, before Theorem 1 and in footnote 2 (pairing), Theorem 1 (Lipschitz condition).
