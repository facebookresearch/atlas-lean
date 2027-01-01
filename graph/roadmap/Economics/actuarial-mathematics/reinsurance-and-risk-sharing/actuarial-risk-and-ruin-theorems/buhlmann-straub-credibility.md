# Buhlmann-Straub weighted credibility estimator

When observations carry known exposure weights, the best linear premium for a risk blends its weighted mean with the collective mean, using a credibility factor that grows with total exposure.

**Setting.** Risks $i=1,\dots,I$ have parameters $\Theta_1,\dots,\Theta_I$, i.i.d. across risks, and observations $X_{ij}$, $j=1,\dots,n_i$, $n_i\ge1$, with known weights $w_{ij}>0$. Risks are independent; given $\Theta_i$ the $X_{ij}$ are conditionally independent with

$$
E[X_{ij}\mid\Theta_i]=\mu(\Theta_i),\qquad \operatorname{Var}(X_{ij}\mid\Theta_i)=\frac{\sigma^2(\Theta_i)}{w_{ij}}.
$$

Let $m=E[\mu(\Theta)]$, $\sigma^2=E[\sigma^2(\Theta)]>0$, $\tau^2=\operatorname{Var}(\mu(\Theta))>0$, $w_{i\cdot}=\sum_j w_{ij}$ and $\overline{X}_i=\sum_j (w_{ij}/w_{i\cdot})X_{ij}$.

**Theorem (Bühlmann and Straub 1970).**

1. The best inhomogeneous linear estimator of $\mu(\Theta_i)$ in mean square, over affine functions of all observations, is

    $$
    Z_i\overline{X}_i+(1-Z_i)\,m,\qquad Z_i=\frac{w_{i\cdot}}{w_{i\cdot}+\sigma^2/\tau^2}.
    $$

2. The best homogeneous linear estimator, over linear predictors whose coefficients on the observations sum to one (unbiased for every collective mean), replaces $m$ by $\hat m=\sum_k (Z_k/Z_\cdot)\overline{X}_k$, where $Z_\cdot=\sum_k Z_k$.

## Depends on

- [Linear credibility premium](credibility-premium.md)

## Proof depends on

None.

## Sources

- H. Bühlmann, E. Straub, Glaubwürdigkeit für Schadensätze, Mitteilungen der Vereinigung Schweizerischer Versicherungsmathematiker 70 (1970)
- Related record on exact credibility: [W. S. Jewell, Credible Means are exact Bayesian for Exponential Families, ASTIN Bulletin 8 (1974) 77–90](https://doi.org/10.1017/s0515036100009193)
