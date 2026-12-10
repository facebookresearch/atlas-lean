# Euler equation as a fixed-point condition

In the [stochastic growth model](stochastic-growth-model-for-gssa.md), if $u'(c_t) \ne 0$, $k_{t+1} > 0$ and $k_{t+1}$ is measurable with respect to the
time-$t$ information, then the Euler equation at $t$ holds if and only if

$$k_{t+1} = \mathbb{E}_t\Bigl\{\beta\frac{u'(c_{t+1})}{u'(c_t)}\bigl[1 - \delta + a_{t+1}f'(k_{t+1})\bigr]k_{t+1}\Bigr\}.$$

The page assumes $k_{t+1} > 0$; the source states the equivalence under $u'(c_t) \ne 0$ and the time-$t$ measurability of $k_{t+1}$. Substituting the capital policy function $K(k_t, a_t)$ into the right-hand side and computing the conditional expectation gives back $k_{t+1} = K(k_t, a_t)$ for all $(k_t, a_t)$ in the relevant area of the state space, so the capital policy function is a fixed point of this construction.

## Depends on

- [Stochastic growth model for GSSA](stochastic-growth-model-for-gssa.md)

## Proof depends on

None.

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 2.2: equation (7) and the sentence after it.
