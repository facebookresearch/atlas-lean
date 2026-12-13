# Quantile distributional reinforcement learning

Quantile distributional reinforcement learning approximates each return distribution by a uniform distribution on $N$ Diracs whose locations estimate quantiles: the quantile projection onto such distributions, the quantile midpoints that minimize the 1-Wasserstein error, the quantile regression and quantile Huber losses used to learn the locations, and the contraction by the factor $\gamma$ of the maximal $\infty$-Wasserstein distance, which may be infinite, under the projected distributional Bellman operator, with the two supporting lemmas of the source's proof.

- [Quantile projection](quantile-projection.md)
- [Quantile midpoints minimize the 1-Wasserstein error on an interval](quantile-midpoints-minimize-w1.md)
- [Quantile regression loss](quantile-regression-loss.md)
- [Quantile Huber loss](quantile-huber-loss.md)
- [The ∞-Wasserstein distance between two quantile projections](infinity-wasserstein-distance-between-quantile-projections.md)
- [A projection onto one quantile after a transition does not increase the maximal ∞-Wasserstein distance between Dirac value distributions](single-quantile-projection-after-a-transition.md)
- [The quantile-projected distributional Bellman operator contracts the maximal ∞-Wasserstein distance](projected-quantile-bellman-operator-contraction.md)
