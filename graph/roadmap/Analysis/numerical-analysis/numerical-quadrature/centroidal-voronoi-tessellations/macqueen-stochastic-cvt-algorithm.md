# MacQueen stochastic CVT algorithm

MacQueen's random sampling algorithm approximates a density-weighted Centroidal Voronoi Tessellation without constructing Voronoi polygons explicitly, updating only the nearest generator $z_{i^*}$ toward each independent sample $w_n \sim \rho / \int_\Omega \rho$ via a running sample mean with weight $1 / (j_{i^*} + 1)$.

Let $d \ge 1$, let $k \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded convex open domain, and let $\rho \in L^1(\Omega)$ be nonnegative with total mass $M = \int_\Omega \rho(y)\,dy > 0$, inducing the probability density $p(y) = \rho(y) / M$ on $\Omega$.

**(1) Algorithm definition.** Initialize pairwise distinct generators $z_1^{(0)}, \dots, z_k^{(0)} \in \Omega$ and integer counters $j_1^{(0)} = \dots = j_k^{(0)} = 1$. At each step $n = 0, 1, 2, \dots$, draw an independent random sample $w_n \in \Omega$ distributed according to $p$, select the unique nearest generator index $i^*$ satisfying $|w_n - z_{i^*}^{(n)}| = \min_{1 \le i \le k} |w_n - z_i^{(n)}|$ (breaking measure-zero ties arbitrarily), and update only generator $i^*$:

$$
z_{i^*}^{(n+1)} = \frac{j_{i^*}^{(n)} z_{i^*}^{(n)} + w_n}{j_{i^*}^{(n)} + 1} = z_{i^*}^{(n)} - \frac{1}{j_{i^*}^{(n)} + 1}\bigl(z_{i^*}^{(n)} - w_n\bigr), \qquad j_{i^*}^{(n+1)} = j_{i^*}^{(n)} + 1,
$$

leaving $z_i^{(n+1)} = z_i^{(n)}$ and $j_i^{(n+1)} = j_i^{(n)}$ unchanged for all $i \neq i^*$.

**(2) Convex-hull invariance and stochastic-gradient direction.** Because each update is a convex combination of $z_{i^*}^{(n)} \in \Omega$ and $w_n \in \Omega$, every iterate remains inside $\Omega$. Conditioned on $Z^{(n)}$, the vector $g^{(n)} = 2 M (z_{i^*}^{(n)} - w_n) e_{i^*}$ is an unbiased estimator of $\nabla \mathcal{F}(Z^{(n)})$, so MacQueen's update steps in the negative stochastic-gradient direction with effective step size $(2 M (j_{i^*}^{(n)} + 1))^{-1}$ proportional to $1 / (j_{i^*}^{(n)} + 1)$.

## Depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)
- [Critical-point characterization of centroidal Voronoi tessellations](cvt-critical-point-characterization.md)

## Proof depends on

None.

## Sources

- [J. MacQueen, *Some methods for classification and analysis of multivariate observations*, Proc. Fifth Berkeley Symposium on Mathematical Statistics and Probability, Vol. 1, Univ. California Press, 1967, pp. 281–297](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Fifth-Berkeley-Symposium-on-Mathematical-Statistics-and/chapter/Some-methods-for-classification-and-analysis-of-multivariate-observations/bsmsp/1200512992), Section 2.
- [Q. Du, V. Faber and M. Gunzburger, *Centroidal Voronoi Tessellations: Applications and Algorithms*, SIAM Review 41(4) (1999), 637–676](https://doi.org/10.1137/s0036144599352836), Section 6.1.
