# SGD rates and learnability of convex-Lipschitz-bounded problems

This node collects stochastic gradient descent guarantees for convex-Lipschitz-bounded learning problems.

## Expansion

The unprojected comparator rate, the expected sample bound for the unprojected learner, and the strongly convex uniform-average rate are separate results. The projection inequality supplies a proof ingredient, not the projected learning guarantee itself.

1. **Exact projected rate.** Let $B,\rho>0$, let $T\ge1$ be an integer, and let the risk $L_D$ be convex. For a nonempty closed convex hypothesis class $H$ contained in the radius-$B$ ball, start at the Euclidean projection $w_1=\operatorname{Proj}_H(0)$ of $0$ onto $H$ and use the updates $w_{t+1}=\operatorname{Proj}_H(w_t-\eta v_t)$ with $\eta=B/(\rho\sqrt T)$, where the random vectors $v_t$ satisfy $\|v_t\|\le\rho$ and $\mathbb E[v_t\mid w_t]\in\partial L_D(w_t)$ almost surely. Show that the averaged iterate belongs to $H$ and has expected excess risk at most $B\rho/\sqrt T$ relative to $\inf_{w\in H}L_D(w)$.
2. **Projected sample thresholds.** For the sample bounds, take each $v_t$ to be a subgradient at $w_t$ of the loss on a fresh example $z_t$, chosen measurably from the first $t$ examples, where $z_1,\ldots,z_m$ are independent with law $D$, under the loss and integrability assumptions of the [sample bound for unprojected SGD](sgd-expected-risk-sample-bound.md). State the expected excess guarantee at $T=m\ge B^2\rho^2/\varepsilon^2$ and, for $0<\delta<1$, the one-run guarantee of excess at most $\varepsilon$ with probability at least $1-\delta$ at $m\ge B^2\rho^2/(\varepsilon^2\delta^2)$. The latter uses Markov's inequality on the nonnegative excess of the feasible output. Account also for an arbitrary feasible start: the initial comparator distance can be $2B$, and tuning the step size to this bound makes both sample thresholds four times as large.
3. **Confidence boosting.** State a separate confidence-boosting procedure with its probability and sample guarantees, distinct from the one-run Markov bound.

## Depends on

- [Convex-Lipschitz-bounded and convex-smooth-bounded learning problems](convex-lipschitz-bounded-and-convex-smooth-bounded-learning.md)

## Related topics

- [Convergence of stochastic gradient descent](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/integral-sgd-average-sub-le.md)

## Proof depends on

- [Euclidean projection does not increase distance to a feasible comparator](projection-distance-to-comparator.md)
- [Expected comparator bound for averaged unprojected SGD](unprojected-sgd-comparator-rate.md)
- [Sample size for expected excess risk of unprojected SGD](sgd-expected-risk-sample-bound.md)
- [Expected rate of averaged SGD for a strongly convex objective](strongly-convex-sgd-average-rate.md)

## Sources

- Understanding Machine Learning: From Theory to Algorithms — Shalev-Shwartz, Ben-David / Cambridge University Press, Theorem 14.8, Sec 14.5, Theorem 14.11. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
