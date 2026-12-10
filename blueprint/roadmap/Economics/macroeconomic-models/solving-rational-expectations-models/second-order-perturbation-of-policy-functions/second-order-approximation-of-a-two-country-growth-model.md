# Second-order approximation of a two-country growth model

A planner maximizes

$$\mathbb{E}_0\sum_t\beta^t\Bigl[\frac{C_{1t}^{1-\gamma} - 1}{1 - \gamma} + \frac{C_{2t}^{1-\gamma} - 1}{1 - \gamma}\Bigr]$$

subject to

$$C_{1t} + C_{2t} + K_{1t+1} - (1 - \delta)K_{1t} + K_{2t+1} - (1 - \delta)K_{2t} = A_{1t}K_{1t}^\alpha + A_{2t}K_{2t}^\alpha,$$

with $\ln A_{it} = \rho_i\ln A_{it-1} + \tilde\eta\sigma\epsilon_{it}$, $i = 1, 2$, and independent standard normal $\epsilon_{it}$, $\rho_i \in (-1, 1)$. The competitive
allocation with complete asset markets solves this problem. Its optimality conditions are the resource constraint, $C_{1t} = C_{2t}$, and for $i = 1, 2$

$$C_{1t}^{-\gamma} = \beta\,\mathbb{E}_t\bigl[C_{1t+1}^{-\gamma}\bigl(\alpha A_{it+1}K_{it+1}^{\alpha-1} + 1 - \delta\bigr)\bigr].$$

In the form $\mathbb{E}_tf(y_{t+1}, y_t, x_{t+1}, x_t) = 0$ the source treats this economy as having two endogenous predetermined variables and one control.

## Depends on

- [Second-order perturbation algorithm](second-order-perturbation-algorithm.md)

## Proof depends on

None.

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>, Section 5.2 (printed pp.767–769).
