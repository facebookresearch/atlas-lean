# Behavior-based pricing duopoly

A behavior-based pricing duopoly is a two-period price competition in which firms learn whom they served in the first period and may quote second-period prices that depend on each consumer's purchase history, allowing them to poach the rival's customers.

**Setting.** Take the Hotelling linear city with linear transport $t>0$, firm $A$ at $0$, firm $B$ at $1$, zero marginal cost, and consumers whose location $x\in[0,1]$ is fixed across both periods. Each consumer buys one unit per period. Firms and consumers discount period 2 by $\delta\in[0,1]$.

**Definition (behavior-based pricing game).** In period 1 firms simultaneously set $p_A,p_B$ and consumers buy. In period 2 each firm $k$ observes its own period-1 customers and quotes two prices: $\alpha_k$ to its own past customers and $\beta_k$ to the rival's past customers. A consumer who bought from $A$ in period 1 then compares

$$
\alpha_A+tx\quad\text{with}\quad \beta_B+t(1-x),
$$

and symmetrically for $B$'s past customers. Consumers are forward-looking in period 1. The solution concept is perfect Bayesian equilibrium. The *uniform-pricing benchmark* forces $\alpha_k=\beta_k$.

## Depends on

- [Hotelling linear city](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Proof depends on

- [Hotelling linear city](../oligopoly-and-product-differentiation/hotelling-linear-city-model.md)

## Sources

- [Fudenberg and Tirole (2000), Customer Poaching and Brand Switching, RAND Journal of Economics 31](https://doi.org/10.2307/2696352)
