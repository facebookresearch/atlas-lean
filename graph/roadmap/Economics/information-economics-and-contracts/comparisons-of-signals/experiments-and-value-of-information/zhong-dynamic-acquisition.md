# Zhong optimal dynamic information acquisition

A discounting decision maker who pays a convex flow cost of posterior-separable information optimally seeks Poisson signals that confirm her current leaning and arrive at a decreasing rate, rather than gradual diffusion learning.

**Setting.** Finite states and actions, prior $\mu_0$, discount rate $r>0$. In continuous time the decision maker chooses a belief martingale $(\mu_t)$ and a stopping time, then acts. The flow informativeness $I_t$ is the rate of expected increase of a convex function $\phi$ of beliefs, a posterior-separable measure, and the flow cost $c(I_t)$ is strictly increasing and strictly convex.

**Theorem (Zhong 2022).** The optimal policy is Poisson learning: at each instant before stopping, the belief either jumps to a posterior at which the decision maker stops and takes the action currently favored, or, absent arrival, drifts continuously away from that action; the arrival intensity decreases over time. Diffusive learning is strictly suboptimal.

$$
d\mu_t=(\nu_t-\mu_t)\,dN_t-\lambda_t(\nu_t-\mu_t)\,dt,\qquad dN_t\text{ a Poisson jump with intensity }\lambda_t .
$$

## Expansion

- Formulate the problem as a dynamic program on beliefs with a flow constraint on informativeness.
- Discounting makes delay costly while convex cost favors smooth flow; compare jump and diffusion contributions in the HJB equation.
- Show confirmatory Poisson jumps to stopping beliefs maximize the expected discounted gain per unit informativeness.

## Depends on

- [Posterior-separable information cost](posterior-separable-information-cost.md)

## Proof depends on

- [Posterior-separable information cost](posterior-separable-information-cost.md)

## Sources

- [Zhong, W. (2022). Optimal Dynamic Information Acquisition. Econometrica 90, 1537–1582](https://doi.org/10.3982/ecta17787)
