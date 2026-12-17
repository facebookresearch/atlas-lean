# Minimax high-probability lower bound for finite-variance mean estimation

Even for fixed confidence $\delta \in (2 e^{-n/4}, 1/2)$, no estimator can uniformly beat the sub-Gaussian error scale $\sigma \sqrt{\log(1/\delta)/n}$ over all distributions with mean $\mu$ and variance $\sigma^2$, and for Gaussian samples the empirical mean is exact minimax optimal.

1. **Finite-variance minimax lower bound (Devroye–Lerasle–Lugosi–Oliveira / Lugosi–Mendelson Theorem 1).** Let $n > 5$ be an integer, let $\mu \in \mathbb{R}$, $\sigma > 0$, and $\delta \in (2 e^{-n/4}, 1/2)$. For any measurable mean estimator $\hat{\mu}_n : \mathbb{R}^n \to \mathbb{R}$, there exists a probability distribution $P$ on $\mathbb{R}$ with mean $\mu$ and variance $\sigma^2$ such that for i.i.d. $X_1, \dots, X_n \sim P$,

$$
\mathbb{P}\left(|\hat{\mu}_n - \mu| > \sigma \sqrt{\frac{\log(1/\delta)}{n}}\right) \ge \delta.
$$

2. **Gaussian benchmark optimality (Catoni Proposition 6.1).** For any measurable mean estimator $\hat{\theta} : \mathbb{R}^n \to \mathbb{R}$, any variance $v > 0$, and any deviation level $\eta > 0$, there exists a mean $m \in \mathbb{R}$ such that for i.i.d. observations $Y_1, \dots, Y_n \sim \mathcal{N}(m, v)$ with empirical mean $M = \frac{1}{n} \sum_{i=1}^n Y_i$,

$$
\mathbb{P}(\hat{\theta} \ge m + \eta) \ge \mathbb{P}(M \ge m + \eta) \qquad \text{or} \qquad \mathbb{P}(\hat{\theta} \le m - \eta) \ge \mathbb{P}(M \le m - \eta).
$$

## Depends on

- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)

## Proof depends on

- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)
- [Le Cam's two-point bound](../../../../Probability/statistical-estimation/minimax-lower-bounds/lecam-two-point.md)

## Sources

- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Theorem 1. <https://doi.org/10.1007/s10208-019-09427-x>
- L. Devroye, M. Lerasle, G. Lugosi, and R. I. Oliveira, *Sub-Gaussian mean estimators*, The Annals of Statistics 44(6) (2016), 2695–2725, Theorem 3.1. <https://doi.org/10.1214/16-AOS1440>
- O. Catoni, *Challenging the empirical mean and empirical variance: a deviation study*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 48(4) (2012), 1148–1185, Proposition 6.1. <https://doi.org/10.1214/11-AIHP454>
