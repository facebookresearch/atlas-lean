# Covariances for a block prediction target

Predicting a block average can change both the observation-to-target covariances and the target variance. Leaving the observations fixed leaves their covariance matrix unchanged.

Let $X_1,\ldots,X_n$ be real square-integrable observations and $Z(t_1),\ldots,Z(t_m)$ square-integrable values of the same property on a probability space. Fix $b_k\geq0$, $\sum_k b_k=1$, and set $T_B=\sum_k b_k Z(t_k)$. The covariance inputs for prediction of this finite block average are

$$
K_{ij}=\operatorname{Cov}(X_i,X_j),\qquad
(c_B)_i=\sum_k b_k\operatorname{Cov}(X_i,Z(t_k)),\qquad
\sigma_B^2=\sum_{k,\ell}b_k b_\ell\operatorname{Cov}(Z(t_k),Z(t_\ell)).
$$

Consequently, if all observations and target components have a common unknown mean, ordinary kriging uses $Kw+\lambda\mathbf{1}=c_B$ and $\mathbf{1}^{\mathsf T}w=1$. Its error variance at such weights is $\sigma_B^2+w^{\mathsf T}Kw-2w^{\mathsf T}c_B$. A one-site target of weight one recovers point prediction.

## Why the target enters twice

Take covariance with $X_i$ to get the single sum; expand $\operatorname{Cov}(T_B,T_B)$ to get the double sum, **including** the diagonal terms. Neither expression is generally obtained by evaluating the point model at the block centroid. A composite observation is handled the same way on the observation side: average over both measurement supports for $K_{ij}$.

For a uniform continuous block of finite positive volume, replace the single and double weighted sums by normalized single and double integrals when the field is integrable in mean square and covariance can be interchanged with integration. A finite grid then approximates those integrals; the centroid rule is one approximation, not the definition. A smaller variance of the block itself is not a guarantee that every block is easier to predict than every point.

## Depends on

- [Spatial support of an observation](observation-support.md)
- [Covariance matrix of a random vector](../../../Probability/moments/covariance-matrices/cov-matrix.md)
- [Ordinary-kriging error variance](../../../Probability/not-yet-classified/part-09/kriging-variance/kriging-error-variance.md)

## Proof depends on

- [Variance of a linear combination as a quadratic form](../../../Biology/statistical-genetics/ld-score-regression-and-summary-statistics/ld-score-regression/variance-fun-sum-mul-eq.md)
- [Optimality of the ordinary-kriging weights](../../../Probability/not-yet-classified/part-09/kriging-variance/kriging-error-variance-le.md)

## Sources

- D. G. Rossiter, [*An introduction to applied geostatistics*, Lecture 5](https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf), “Topic: Block Kriging,” especially “Block Ordinary Kriging,” “The Block Kriging system” and “Integration of semivariances for block kriging.”
- [*Choosing the Discretization Level for Block Property Estimation*](https://geostatisticslessons.com/lessons/discretization), “Introduction” (average data-to-block covariance), “Discretization” (block mean) and “Discretization Error” (four-index sum of pairwise covariances for a two-dimensional grid).
