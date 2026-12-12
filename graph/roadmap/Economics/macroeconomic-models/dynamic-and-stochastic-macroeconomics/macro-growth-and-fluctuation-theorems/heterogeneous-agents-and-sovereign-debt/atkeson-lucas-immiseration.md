# Atkeson-Lucas immiseration under private information

In efficient allocations of an endowment economy where agents privately observe i.i.d. taste shocks, the cross-sectional distribution of utility entitlements spreads out without bound and almost every agent's consumption converges to its lower bound.

**Setting.** A continuum of agents has utility $\mathbb{E}_0\sum_{t\ge0}\beta^t\theta_tu(c_t)$ with $\beta\in(0,1)$, $u$ strictly increasing, strictly concave, $C^1$, $u'(0^+)=\infty$, and taste shocks $\theta_t$ drawn i.i.d. across agents and dates from a finite set of at least two positive values; $\theta_t$ is privately observed. Aggregate endowment is constant. An allocation maps reported histories to consumption; it is incentive compatible if truthful reporting is optimal, and efficient if it minimizes the resources needed to deliver given initial utility entitlements subject to incentive compatibility.

**Theorem (Atkeson and Lucas 1992).** In any efficient allocation with nondegenerate incentive provision:

1. Each agent's continuation utility entitlement satisfies an inverse Euler condition making $1/u'(c_t)$ a nonnegative martingale along the agent's history, adjusted for the shadow interest rate.
2. The cross-sectional distribution of utility entitlements has no nondegenerate stationary limit: its dispersion grows without bound over time.
3. For almost every agent, consumption converges to its lower bound.

## Expansion

- Formulate the efficient problem recursively in promised utility; first-order conditions for current consumption and continuation promises give the inverse Euler equation.
- Apply the martingale convergence theorem to $1/u'(c_t)$: it converges almost surely.
- Incentive compatibility requires continuation utilities to vary with reports at any interior limit, so convergence can occur only at the lower bound, which forces spreading of the distribution.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Atkeson and Lucas (1992), On Efficient Distribution with Private Information, Review of Economic Studies 59(3), 427-453](https://doi.org/10.2307/2297858)
