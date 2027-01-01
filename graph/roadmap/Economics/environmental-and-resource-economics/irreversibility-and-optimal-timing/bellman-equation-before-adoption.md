# Bellman equation before adoption

In the model of the optimal timing of an irreversible
emission reduction, with discount rate $r$, drift $\alpha$ and volatility $\sigma_1$ of the cost
shift $\theta$ in the social cost of the pollutant, natural decay rate $\delta$, emission
coefficient $\beta$ and volatility $\sigma_2$ of the pollutant stock $M$, and emissions $E_0$ before
adoption, a function $W(\theta, M)$ solves the Bellman equation of the no-adopt region if it is
twice continuously differentiable on $\theta > 0$ and, at every $\theta > 0$ and every $M$,

$$rW = -\theta M^2 + (\beta E_0 - \delta M) W_M + \alpha\theta W_\theta
+ \tfrac12\sigma_1^2\theta^2 W_{\theta\theta} + \tfrac12\sigma_2^2 W_{MM},$$

where the subscripts denote partial derivatives.

## Sources

- introduced here, for the Bellman equation (31) of R. S. Pindyck, "Optimal timing problems in environmental economics", Journal of Economic Dynamics and Control 26(9–10) (2002), 1677–1697 (the version read: the published version on the author's site): Section 3 (p. 1689), which is stated there for the value function in the no-adopt region, where $\theta$ is below the free boundary $\theta^*(M)$ at which the policy is adopted.
