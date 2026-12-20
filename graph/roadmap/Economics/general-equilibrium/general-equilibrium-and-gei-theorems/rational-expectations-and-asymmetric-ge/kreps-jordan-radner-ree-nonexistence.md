# Nonexistence of rational expectations equilibrium

Rational expectations equilibria need not exist: Kreps gave an exchange economy with none, and Jordan and Radner gave an example, with one-dimensional information and one relative price, whose nonexistence survives all small perturbations.

**Setting.** There are two traders and two commodities, so the price space is $\Delta^\circ$ of dimension $1$. Trader 1 observes an information variable $s$ with values in an interval $T\subset\mathbb{R}$ and a continuous distribution; trader 2 observes nothing. Utilities are smooth, strictly increasing, strictly concave and state dependent; endowments are strictly positive. Let $p^*(t)$ be the full-communication equilibrium price when $s=t$ is known to both traders, and $\hat p(t)$ the equilibrium price when trader 2 uses only the prior.

**Theorem (Kreps 1977; Jordan and Radner 1982).** There are economies of this form with no rational expectations price function. Moreover, there is such an economy, with information dimension $m=1$ equal to the price dimension $L-1=1$, such that every economy obtained by a sufficiently small smooth perturbation of the utilities also has no rational expectations price function.

**Mechanism.** In the Jordan–Radner construction, use market clearing and optimality to rule out nonrevealing price fibers, evaluating the uninformed trader's demand under the posterior conditional on the observed price. Then show that the full-communication equilibrium prices cannot be chosen to reveal the pooled signal almost surely. A collision on a null set alone does not suffice.

## Expansion

- Construct utilities for which $p^*$ is non-injective, folding the interval $T$, while $\hat p$ is strictly monotone.
- Show a rational expectations price function must be locally either injective, hence equal to $p^*$, or locally constant, hence equal to $\hat p$.
- Derive a contradiction on each piece and at junctions between pieces using continuity and market clearing.
- Check the defining inequalities are strict, so they persist under small smooth perturbations.

## Depends on

- [Noisy rational expectations price function](noisy-ree-price-function.md)

## Proof depends on

None.

## Sources

- Kreps, D. M. (1977). [A note on 'fulfilled expectations' equilibria, *Journal of Economic Theory* 14, 32-43](https://doi.org/10.1016/0022-0531(77)90083-7).
- Jordan, J. S. and Radner, R. (1982). Rational expectations in microeconomic models: an overview. *Journal of Economic Theory* 26, 201-223.
