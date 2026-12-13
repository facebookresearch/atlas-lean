# Lynch-Lande critical rate of environmental change

When the optimum moves at a constant rate, the mean phenotype settles at a fixed lag and the population has positive asymptotic growth only if the speed of environmental change is below a critical value set by genetic variance, selection width and growth rate.

Let fitness be $W(z)=W_{\max}\exp(-(z-\theta_t)^2/(2\omega^2))$ with $\omega^2>0$ and $\theta_t=kt$, $k\in\mathbb{R}$, phenotypes normal with variance $\sigma_P^2$ and constant additive variance $0<\sigma_G^2\le\sigma_P^2$, mean dynamics $\bar z_{t+1}-\bar z_t=\sigma_G^2(\theta_t-\bar z_t)/(\omega^2+\sigma_P^2)$, and deterministic log growth per generation $r_t=r_0-(\theta_t-\bar z_t)^2/(2(\omega^2+\sigma_P^2))$ with $r_0>0$ the growth rate at zero lag net of the variance load.

**Theorem (Lynch and Lande, 1993; Bürger and Lynch, 1995).** Under the hypotheses above the lag converges to $d^\ast$ and

$$
d^\ast=\frac{k(\omega^2+\sigma_P^2)}{\sigma_G^2},\qquad \lim_{t\to\infty}r_t>0\iff|k|<k_c=\sigma_G^2\sqrt{\frac{2r_0}{\omega^2+\sigma_P^2}}.
$$

At $|k|=k_c$ the limiting growth rate is zero; demographic and environmental stochasticity are not included, so this is a deterministic persistence threshold.

## Depends on

None.

## Proof depends on

- [Mean fitness of a multivariate normal trait](../../lande-s-selection-gradient/mean-fitness-mv.md)
- [Lande's equation for multivariate traits](../../lande-s-selection-gradient/selection-differential-mv-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mean fitness under Gaussian selection with lag.
2. Lag equilibrium from Lande's equation.
3. Persistence condition and critical rate.

## Sources

- [R. Burger and M. Lynch, *Evolution and extinction in a changing environment: a quantitative-genetic analysis*, Evolution 49 (1995), 151-163](https://doi.org/10.1111/j.1558-5646.1995.tb05967.x)
- M. Lynch and R. Lande, *Evolution and extinction in response to environmental change*, in Biotic Interactions and Global Change, Sinauer (1993), 234-250.
