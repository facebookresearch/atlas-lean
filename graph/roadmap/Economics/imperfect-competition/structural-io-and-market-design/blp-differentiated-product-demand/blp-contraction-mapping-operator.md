# BLP market-share inversion operator

The Berry–Levinsohn–Pakes inversion operator updates a candidate mean-utility vector by adding the log ratio of observed to predicted market shares, turning demand inversion into a fixed-point problem on $\mathbb{R}^J$.

Given a [BLP random-coefficients logit demand model](random-coefficients-logit-demand-model.md) with aggregate market-share map $s(\cdot; \theta_2) : \mathbb{R}^J \to \Delta_{++}^J$ and an observed inside-share vector $s^{\mathrm{obs}} \in \Delta_{++}^J$ ($s_j^{\mathrm{obs}} > 0$ for every $j \in \{1, \dots, J\}$ and $\sum_{j=1}^{J} s_j^{\mathrm{obs}} < 1$), define the **BLP operator** $T : \mathbb{R}^J \to \mathbb{R}^J$ coordinatewise by

$$
T_j(\delta) = \delta_j + \log s_j^{\mathrm{obs}} - \log s_j(\delta; \theta_2), \qquad j = 1, \dots, J.
$$

Because $s_j^{\mathrm{obs}} > 0$ and $s_j(\delta; \theta_2) \in (0, 1)$ for every $\delta \in \mathbb{R}^J$, $T$ is well-defined and smooth on all of $\mathbb{R}^J$, and $\delta^* \in \mathbb{R}^J$ is a fixed point $T(\delta^*) = \delta^*$ if and only if $s(\delta^*; \theta_2) = s^{\mathrm{obs}}$.

## Depends on

- [BLP random-coefficients logit differentiated-product demand model](random-coefficients-logit-demand-model.md)

## Proof depends on

None.

## Sources

- Steven Berry, James Levinsohn, and Ariel Pakes, "Automobile Prices in Market Equilibrium", *Econometrica* 63(4):841–890, 1995, [doi:10.2307/2171802](https://doi.org/10.2307/2171802), Section 6 (Equation (6.8), p. 866) and Appendix I (pp. 887–889).
