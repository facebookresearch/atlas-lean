# Kartik strategic communication with lying costs

When misreporting is costly and messages are bounded, no equilibrium fully separates the sender's types; instead low types separate with inflated claims and high types pool at the top of the message space.

**Setting.** Types $\theta\in[0,1]$ with a positive continuous density; messages $m\in[0,1]$ read as claims about the type. Receiver payoff $U^R(a,\theta)$ with ideal action $a^R(\theta)$; sender payoff $U^S(a,\theta)-k\,C(m,\theta)$ with $k>0$. Payoffs are smooth, strictly concave in $a$, with $U_{12}>0$; $a^S(\theta)>a^R(\theta)$ for all $\theta$; $C(\cdot,\theta)$ is minimized at $m=\theta$ with $C_{12}<0$.

**Theorem (Kartik 2009).**

- No perfect Bayesian equilibrium is fully separating.
- There is an LSHP equilibrium: for some $\underline\theta\in[0,1)$, types below $\underline\theta$ send $\rho^*(\theta)$ and receive $a^R(\theta)$, where $\rho^*(0)=0$ and

    $$
    \rho^{*\prime}(\theta)=\frac{U^S_1(a^R(\theta),\theta)\,a^{R\prime}(\theta)}{k\,C_1(\rho^*(\theta),\theta)},
    $$

    so $\rho^*(\theta)>\theta$ for $\theta>0$; types in $[\underline\theta,1]$ pool on messages at the top of $[0,1]$.

## Expansion

- In a separating equilibrium the sender's first-order condition yields the differential equation for $\rho^*$, which strictly inflates language.
- The solution reaches $m=1$ at a type strictly below $1$, so separation cannot be completed with bounded messages.
- Glue the separating segment to a top pool of interval partitions satisfying boundary indifference, and verify global incentive compatibility via single crossing.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Kartik, N. (2009). Strategic Communication with Lying Costs. Review of Economic Studies 76, 1359–1395](https://doi.org/10.1111/j.1467-937x.2009.00559.x)
