# Endogenous credit cycles

In a competitive credit economy with limited commitment and endogenous debt limits, equilibria are the bounded
nonnegative solutions of a forward difference equation $\phi_{t-1} = f(\phi_t)$ for the debt limit. If the positive steady
state $\phi_s$ is unique, $f$ is differentiable there and $f'(\phi_s) < -1$, there is a two-period cycle $\phi_1 < \phi_s < \phi_2$: credit conditions can
oscillate purely because of beliefs. With power utilities this happens on an explicit, nonempty set of parameters.

## Idea

The difference equation comes from the participation constraint of borrowers: today's debt limit is the largest one a
borrower prefers to repay given tomorrow's limit. When $f$ is decreasing near the steady state, a lower limit expected
tomorrow supports a higher limit today and conversely; if moreover $f'(\phi_s) < -1$, this see-saw gives a two-period
cycle. The source motivates the decreasing case by the terms-of-trade effect of a tighter limit: with power utilities, a
lower debt limit improves the borrower's terms of trade enough that $f$ falls steeply near the steady state when the
monitoring-to-temptation ratio $\pi/\lambda$ is large.

## Statements

- [Two-period cycles of the debt limit](two-period-credit-cycles.md)
- [Credit cycles with power utilities](credit-cycles-with-power-utilities.md)
- [Cycles from an elasticity condition](cycles-from-an-elasticity-condition.md)
- [Cycles from an elasticity of credit supply](cycles-from-an-elasticity-of-credit-supply.md)
- [Borrower utility falls near the unconstrained debt limit](borrower-utility-near-the-unconstrained-debt-limit.md)
- [Borrower utility near the debt limit under Nash bargaining](borrower-utility-near-the-debt-limit-under-nash-bargaining.md)
- [Debt-limit dynamics in endowment and secured-lending variants](debt-limit-dynamics-in-endowment-and-secured-lending-variants.md)
- [Sunspot cycles of the debt limit](sunspot-credit-cycles.md)
- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md) — the model and the debt-limit dynamics

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Sections II–IV and Appendix A.
