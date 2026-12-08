# Wasserstein barycenter of probability measures

A Wasserstein barycenter of probability measures $\mu_1, \dots, \mu_m \in \mathcal{P}_2(\mathbb{R}^d)$ with positive weights $\lambda_1, \dots, \lambda_m$ summing to $1$ is a Fréchet mean minimizing the weighted average squared quadratic Wasserstein distance $\sum_{i=1}^m \lambda_i W_2^2(\nu, \mu_i)$.

Let $d \ge 1$, let $m \ge 1$, let $\mu_1, \dots, \mu_m \in \mathcal{P}_2(\mathbb{R}^d)$ be Borel probability measures with finite second moments, and let weights $\lambda_1, \dots, \lambda_m > 0$ satisfy $\sum_{i=1}^m \lambda_i = 1$. A probability measure $\bar{\mu} \in \mathcal{P}_2(\mathbb{R}^d)$ is a **Wasserstein barycenter** of $(\mu_1, \dots, \mu_m)$ with weights $(\lambda_1, \dots, \lambda_m)$ if it minimizes the barycenter functional:

$$
\bar{\mu} \in \arg\min_{\nu \in \mathcal{P}_2(\mathbb{R}^d)} \sum_{i=1}^m \lambda_i\, W_2^2(\nu, \mu_i).
$$

When $m = 2$ with weights $(1 - t, t)$ ($t \in (0, 1)$), the Wasserstein barycenter coincides with McCann's displacement interpolant at time $t$; for $m$ Dirac masses $\delta_{x_1}, \dots, \delta_{x_m}$, it reduces to the Euclidean barycenter $\delta_{\sum_{i=1}^m \lambda_i x_i}$.

## Depends on

- [Wasserstein distance of order $p$](../wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

None.

## Sources

- M. Agueh and G. Carlier, [*Barycenters in the Wasserstein space*](https://doi.org/10.1137/100805741), SIAM J. Math. Anal. 43(2) (2011), 904–924: Section 3.
