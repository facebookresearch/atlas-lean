# Kubler-Schmedders stationary equilibria with collateral

Infinite-horizon asset-pricing economies with heterogeneous agents, incomplete markets and collateral constraints have stationary Markov equilibria on a state space of shocks and the wealth distribution.

**Setting.** Time $t=0,1,\dots$; exogenous shocks $s_t$ follow a Markov chain on a finite set with transition matrix $\Pi$. There are $H$ infinitely lived households with time-separable, discounted, strictly concave, strictly increasing utilities satisfying an Inada condition, positive endowments depending on $s_t$, a durable Lucas tree, and financial securities. Every short position must be backed by holdings of the tree as collateral; default delivers the collateral.

**Theorem (Kubler and Schmedders 2003).** There exists a stationary Markov equilibrium: a compact set $\Omega$ of normalized wealth distributions, a measurable transition $\phi$ from $(s,\omega)$ to next-period distributions, and price and policy functions on $\{s\}\times\Omega$, such that the induced process

$$
\omega_{t+1}=\phi(s_t,\omega_t,s_{t+1})
$$

together with those functions is a competitive equilibrium from every initial state in $\Omega$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Use collateral to bound short positions, which yields a compact endogenous state space of normalized wealth distributions.
- Construct an equilibrium correspondence for finite-horizon truncations and show it is upper hemicontinuous with nonempty compact values.
- Pass to the infinite horizon via a self-justified set argument and select a measurable transition, giving the stationary Markov equilibrium.

## Sources

- [Kubler, F. and Schmedders, K. (2003). Stationary Equilibria in Asset-Pricing Models with Incomplete Markets and Collateral. Econometrica 71, 1767-1793.](https://doi.org/10.1111/1468-0262.00469)
