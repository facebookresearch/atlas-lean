# Private ERM and DP-SCO setup

On a nonempty closed convex feasible set of diameter at
most `D` in Euclidean space, `L`-Lipschitz losses have attained empirical and population minima (dropping convexity of the losses and differential privacy of the mechanism is derived here), and Euclidean projection is unique. Population finiteness is expressed by integrability
at one feasible point and measurable losses at every feasible point; Lipschitzness propagates
integrability. Both risks are continuous and their randomized expectations are integrable.

A private optimization mechanism is a Markov kernel from datasets to the feasible set,
with differential privacy required on every pair of replacement neighbours. Its performance
measures are expected excess empirical risk on a fixed dataset and expected excess population
risk under independent sampling from `ν`, using both sources of randomness.

For derivative-based algorithms, a fixed rule `g w z`, independent of the remaining dataset,
must give gradients or subgradients with norm at most `L`. The norm bound is explicit also in
the gradient case: Lipschitzness on a constrained set alone does not bound an ambient gradient.
Such sums have replacement sensitivity at most `2 * L`.

## Sources

- R. Bassily, A. Smith and A. Thakurta, "Differentially Private Empirical Risk Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014), arXiv:1405.7085; R. Bassily, V. Feldman, K. Talwar and A. Thakurta, "Private Stochastic Convex Optimization with Optimal Rates", NeurIPS (2019), arXiv:1908.09970.
