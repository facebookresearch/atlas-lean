# Berry mean-utility inversion and uniqueness of differentiated-product demand

For any strictly positive observed inside-share vector summing to less than one and any taste distribution with finite exponential moments, there exists a unique product mean-utility vector $\delta^* \in \mathbb{R}^J$ matching predicted BLP market shares to observed shares.

Consider a [BLP random-coefficients logit demand model](random-coefficients-logit-demand-model.md) with $J \ge 1$ inside products, fixed taste-heterogeneity parameter $\theta_2$ satisfying $\int \exp(\mu_{ij})\, dP_\nu < \infty$ for all $j$, and any observed share vector $s^{\mathrm{obs}} \in \Delta_{++}^J$ ($s_j^{\mathrm{obs}} > 0$ for all $j$ and $\sum_{j=1}^{J} s_j^{\mathrm{obs}} < 1$).

**Theorem (Berry 1994, Lemma 1; BLP 1995, Appendix I; Berry–Gandhi–Haile 2013, Theorem 1).** There exists a **unique** mean-utility vector $\delta^* = \delta(s^{\mathrm{obs}}; \theta_2) \in \mathbb{R}^J$ satisfying

$$
s(\delta^*; \theta_2) = s^{\mathrm{obs}}.
$$

**Proof sketch.** Every inside share $s_j(\delta; \theta_2)$ is strictly increasing in $\delta_j$ and strictly decreasing in $\delta_k$ for $k \neq j$ (connected strict gross substitutes with the outside good $0$), and its Jacobian $S_\delta = \partial s / \partial \delta$ has strictly positive diagonal entries $\int s_{ij}(1 - s_{ij})\, dP_\nu$, strictly negative off-diagonal entries $-\int s_{ij} s_{ik}\, dP_\nu$, and strictly positive row sums $\int s_{ij} s_{i0}\, dP_\nu > 0$. Strict diagonal dominance forces $S_\delta$ to be everywhere invertible, establishing global injectivity (Berry–Gandhi–Haile Theorem 1) and local $C^1$ invertibility by the inverse function theorem; existence (surjectivity onto $\Delta_{++}^J$) follows from the [BLP contraction mapping theorem](blp-contraction-mapping-theorem.md).

## Depends on

- [BLP random-coefficients logit differentiated-product demand model](random-coefficients-logit-demand-model.md)

## Proof depends on

- [BLP random-coefficients logit differentiated-product demand model](random-coefficients-logit-demand-model.md)
- [BLP contraction mapping theorem for demand inversion](blp-contraction-mapping-theorem.md)
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Steven T. Berry, "Estimating Discrete-Choice Models of Product Differentiation", *The RAND Journal of Economics* 25(2):242–262, 1994, [doi:10.2307/2555829](https://doi.org/10.2307/2555829), Section 3, Lemma 1 (pp. 247–249).
- Steven Berry, James Levinsohn, and Ariel Pakes, "Automobile Prices in Market Equilibrium", *Econometrica* 63(4):841–890, 1995, [doi:10.2307/2171802](https://doi.org/10.2307/2171802), Appendix I (pp. 887–889, existence).
- Steven Berry, Amit Gandhi, and Philip A. Haile, "Connected Substitutes and Invertibility of Demand", *Econometrica* 81(5):2087–2111, 2013, [doi:10.3982/ECTA10135](https://doi.org/10.3982/ECTA10135), Theorem 1 and Section 3 (pp. 2091–2097, injectivity under connected substitutes).
