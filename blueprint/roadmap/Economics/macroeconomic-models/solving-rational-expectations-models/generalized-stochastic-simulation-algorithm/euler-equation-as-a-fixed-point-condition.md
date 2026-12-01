# Euler equation as a fixed-point condition

In the [stochastic growth model](stochastic-growth-model-for-gssa.md), if $u'(c_t) \ne 0$, $k_{t+1} > 0$ and $k_{t+1}$ is measurable with respect to the
time-$t$ information, then the Euler equation at $t$ holds if and only if

$$k_{t+1} = \mathbb{E}_t\Bigl\{\beta\frac{u'(c_{t+1})}{u'(c_t)}\bigl[1 - \delta + a_{t+1}f'(k_{t+1})\bigr]k_{t+1}\Bigr\}.$$

Substituting a candidate policy $K$ on the right-hand side therefore defines a map whose fixed points with positive capital satisfy
the Euler equation. Positivity is needed: at $k_{t+1} = 0$ both sides vanish whether or not the Euler equation holds.

## Depends on

- [Stochastic growth model for GSSA](stochastic-growth-model-for-gssa.md)

## Proof depends on

None.

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 2.2: equation (7) and the sentence after it.
