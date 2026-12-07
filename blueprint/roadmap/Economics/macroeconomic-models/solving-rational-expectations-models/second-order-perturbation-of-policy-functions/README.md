# Second-order perturbation of policy functions

For a model $\mathbb{E}_t f(y_{t+1}, y_t, x_{t+1}, x_t) = 0$ with policy functions $y_t = g(x_t, \sigma)$ and
$x_{t+1} = h(x_t, \sigma) + \eta\sigma\epsilon_{t+1}$ with i.i.d., mean-zero, bounded shocks $\epsilon_{t+1}$, the first derivatives $g_\sigma, h_\sigma$ and the cross derivatives
$g_{x\sigma}, h_{x\sigma}$ at the non-stochastic steady state are zero whenever the linear systems that determine them
have unique solutions. A second-order approximation therefore differs from the deterministic one only by constant terms
$\tfrac12 g_{\sigma\sigma}\sigma^2$ and $\tfrac12 h_{\sigma\sigma}\sigma^2$.

## Idea

Perturbing in the scale $\sigma$ of the shocks, every derivative of the equilibrium residual $F(x, \sigma)$ must
vanish at the steady state. The equations for $(g_\sigma, h_\sigma)$ and for $(g_{x\sigma}, h_{x\sigma})$ come out linear and
homogeneous, because the shock has mean zero, so their unique solution is zero. Uncertainty affects a second-order
policy only through a level shift, which is the basis of standard perturbation software.

## Statements

- [Volatility terms vanish to first order in the state](vanishing-first-order-volatility-terms.md)
- [Price-dividend ratio in the Burnside asset-pricing model](price-dividend-ratio-in-the-burnside-asset-pricing-model.md)
- [Second-order approximation of the Burnside price-dividend ratio](second-order-approximation-of-the-burnside-price-dividend-ratio.md)
- [Second-order perturbation algorithm](second-order-perturbation-algorithm.md)
- [Second-order approximation of the stochastic growth model](second-order-approximation-of-the-stochastic-growth-model.md)
- [Second-order approximation of a two-country growth model](second-order-approximation-of-a-two-country-growth-model.md)

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>, Sections 2–3.
