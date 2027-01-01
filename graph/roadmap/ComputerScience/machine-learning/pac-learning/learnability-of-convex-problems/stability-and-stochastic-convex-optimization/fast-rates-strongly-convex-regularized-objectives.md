# Fast rates for regularized objectives

For $\lambda$-strongly convex regularized objectives over linear predictors with Lipschitz losses, population sub-optimality is controlled by twice the empirical sub-optimality plus $O((1+\log(1/\delta))/(\lambda n))$, a fast $1/n$ rate.

Let $\ell(\cdot, y)$ be convex and $L$-Lipschitz with $\mathbb{E}\,|\ell(0, Y)| < \infty$, examples $(x, y)$ with $\|x\| \le B$ in a Hilbert space, $\lambda > 0$, and

$$
F(w) = \mathbb{E}\,\ell(\langle w, x\rangle, y) + \frac{\lambda}{2}\|w\|^{2}, \qquad \hat F(w) = \frac1n\sum_{i=1}^{n}\ell(\langle w, x_i\rangle, y_i) + \frac{\lambda}{2}\|w\|^{2},
$$

with minimizers $w^\star$ and $\hat w$ (which exist and are unique by strong convexity).

**Theorem (Sridharan-Shalev-Shwartz-Srebro).** There is an absolute constant $C$ such that for every $\delta \in (0,1)$, with probability at least $1 - \delta$ over $n$ i.i.d. examples, simultaneously for all $w$,

$$
F(w) - F(w^\star) \le 2\big(\hat F(w) - \hat F(\hat w)\big) + \frac{C L^{2}B^{2}\big(1 + \log(1/\delta)\big)}{\lambda n} .
$$

In particular $F(\hat w) - F(w^\star) = O\big(L^2B^2(1 + \log(1/\delta))/(\lambda n)\big)$.

## Expansion

Strong convexity of $F$ gives $F(w) - F(w^\star) \ge \frac{\lambda}{2}\|w - w^\star\|^2$, which localizes the relevant function class to a ball whose radius shrinks with the excess objective. The Rademacher complexity of linear predictors over that ball, combined with Lipschitz contraction and a peeling argument with Talagrand-type concentration, yields the fixed-point bound with a $1/(\lambda n)$ rate. A good expansion adds pages for localization by strong convexity and the peeling argument.

## Depends on

- [Stability and oracle inequality of Tikhonov-regularized loss minimization](../../../supervised-learning/regularized-loss-minimization-and-sgd/tikhonov-rlm-stability-and-oracle-inequality.md)
- [Generalization bound for norm-bounded linear predictors with Lipschitz loss](../../../generalization-bounds-and-concentration/generalization-bound-for-norm-bounded-linear-predictors-with.md)

## Proof depends on

- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bbm-localized-rademacher-fixed-point-bound.md)
- [The contraction lemma](../../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-complexity-coord-map-le.md)
- [Generalization bound for norm-bounded linear predictors with Lipschitz loss](../../../generalization-bounds-and-concentration/generalization-bound-for-norm-bounded-linear-predictors-with.md)

## Sources

- Karthik Sridharan, Shai Shalev-Shwartz, Nathan Srebro, *Fast rates for regularized objectives*, Advances in Neural Information Processing Systems 21 (NIPS 2008) (2008), Theorem 1 (fast rates for strongly convex regularized objectives). [https://proceedings.neurips.cc/paper_files/paper/2008/hash/abd815286ba1007abfbb8415b83ae2cf-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2008/hash/abd815286ba1007abfbb8415b83ae2cf-Abstract.html)
