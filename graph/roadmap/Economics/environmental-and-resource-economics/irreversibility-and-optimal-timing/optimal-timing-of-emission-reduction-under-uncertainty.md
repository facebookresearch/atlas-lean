# Optimal timing of an irreversible emission reduction under uncertainty

In Pindyck's continuous-time model, $M_t$ is the stock of a pollutant and $\theta_t$ a stochastic shift in its social cost. The cost shift follows the geometric Brownian motion $d\theta = \alpha\theta\,dt + \sigma_1\theta\,dz_1$ with $\alpha < r$, where $r$ is the discount rate. The stock follows the controlled arithmetic Brownian motion $dM = (\beta E - \delta M)\,dt + \sigma_2\,dz_2$, with natural decay rate $\delta \ge 0$, volatilities $\sigma_1, \sigma_2 \ge 0$, and $z_1$ and $z_2$ independent standard Brownian motions. The flow of social benefit is $B(\theta, M) = -\theta M^2$. Emissions are $E = E_0$ until a policy is adopted; at adoption they fall permanently to $0$ at a sunk cost $K = kE_0$ with $k > 0$. The planner chooses the adoption time $\tilde T$ to maximize

$$
W = \mathbb{E}_0\int_0^\infty B(\theta_t, M_t) e^{-rt}\, dt - \mathbb{E}_0\, K e^{-r\tilde T}.
$$

The source's Bellman system for the value functions $W^N(\theta, M)$ before adoption and $W^A(\theta, M)$ after adoption is

$$
rW^N = -\theta M^2 + (\beta E_0 - \delta M) W^N_M + \alpha\theta W^N_\theta + \tfrac12\sigma_1^2\theta^2 W^N_{\theta\theta} + \tfrac12\sigma_2^2 W^N_{MM},
$$

$$
rW^A = -\theta M^2 - \delta M W^A_M + \alpha\theta W^A_\theta + \tfrac12\sigma_1^2\theta^2 W^A_{\theta\theta} + \tfrac12\sigma_2^2 W^A_{MM},
$$

with $W^A(0, M) = W^N(0, M) = 0$. The source determines the free boundary $\theta^\ast(M)$, above which the policy is adopted, by value matching, $W^N(\theta^\ast, M) = W^A(\theta^\ast, M) - K$, and smooth pasting in both $\theta$ and $M$. This page does not claim that the value functions of the stopping problem solve this system.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. S. Pindyck, "Optimal timing problems in environmental economics", *Journal of Economic Dynamics and Control* 26(9–10):1677–1697, 2002, <https://doi.org/10.1016/S0165-1889(01)00090-2>; published version on the author's website: Section 2, equation (3), and Section 3, equations (28)–(37).
