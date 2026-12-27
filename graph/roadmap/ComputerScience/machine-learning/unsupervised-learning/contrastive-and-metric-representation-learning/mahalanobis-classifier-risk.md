# Classifier error and margin error after a Mahalanobis weighting

Fix a distribution $P$ on $\mathbb R^D\times\{0,1\}$ with $D\ge1$, a weighting $M\in\mathcal M$ and a nonempty class $\mathcal H$ of functions from $\mathbb R^D$ to $[0,1]$.
For $(X,Y)\sim P$, the classifier error of $M$, with the events assumed measurable, is

$$
R_{\mathcal H}(M)=\inf_{h\in\mathcal H}P\{|h(MX)-Y|\ge 1/2\}.
$$

The margin of a score $s$ at label $y$ is $(2y-1)(s-1/2)$.
For a margin level $\gamma>0$ and an unpaired sample $(X_i,Y_i)_{i=1}^m$ of $m\ge1$ independent draws from $P$, the empirical margin error is

$$
\widehat R^\gamma_{\mathcal H}(M)=\inf_{h\in\mathcal H}\frac1m\sum_{i=1}^m
\mathbf 1\{(2Y_i-1)(h(MX_i)-1/2)\le\gamma\}.
$$

The population margin error $R^\gamma_{\mathcal H}$ takes the probability of the same margin event in place of its sample frequency. Equality counts as an error in both threshold tests.

## Depends on

- [Mahalanobis weightings of unit spectral norm](mahalanobis-weighting-metrics.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

None.

## Sources

- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf), Advances in Neural Information Processing Systems 28 (2015), §2, p. 3 (classifier error), and §3, p. 4 (margin and sample error before Theorem 3; population margin notation in Theorem 4).
