# Obstfeld-Rogoff ruling out speculative hyperinflations

In the perfect-foresight money-in-utility model, self-fulfilling price-level explosions are ruled out when the marginal utility of money times real balances stays positive as balances vanish, and a small real backing of currency rules them out if the money stock stays bounded away from zero, in particular if it does not shrink.

**Setting.** Continuous time; endowment $y>0$; utility $\int_0^\infty e^{-\rho t}\left(u(c_t)+v(m_t)\right)dt$ with $\rho>0$, $u'(y)>0$, $v$ $C^1$, strictly increasing and strictly concave on $(0,\infty)$; money $M_t=M_0e^{\mu t}$ with $\rho+\mu>0$, lump-sum transfers; a steady state $m^*>0$ with $v'(m^*)=(\rho+\mu)u'(y)$. Equilibria are positive paths with

$$
\dot m_t=m_t\left(\rho+\mu-\frac{v'(m_t)}{u'(y)}\right).
$$

A *speculative hyperinflation* is an equilibrium with $m_0<m^*$ and $m_t\to0$.

**Proposition (continuous-time illustration).** These claims refer to the displayed continuous-time endowment model. For cases 1–2 impose household solvency and transversality in addition to the Euler path; in case 1 it suffices that the drift is bounded above by a negative constant near zero. Obstfeld and Rogoff (1983), Sections I–III, prove the related discrete-time result for capital and fiat money and analyze fractional capital backing.

1. If $\liminf_{m\downarrow0}m\,v'(m)>0$, no speculative hyperinflation exists.
2. If $v'$ is bounded near $0$, a speculative hyperinflation starts from every $m_0\in(0,m^*)$.
3. If the government guarantees to redeem each unit of currency for $\kappa>0$ units of goods and $\mu\ge0$, then $m_t\ge\kappa M_0$ for all $t$ and no speculative hyperinflation exists.

## Expansion

- On $(0,m^*)$ the drift is negative, so paths starting below $m^*$ decrease monotonically toward $0$.
- In case 1 the drift is bounded above by a negative constant near $m=0$ (it need not have a finite limit), so the path reaches $0$ in finite time, contradicting positivity.
- In case 2 the drift is bounded by $Km$ in absolute value near $0$, so $m_t\ge m_0e^{-Kt}>0$ for all $t$; the transversality condition holds since $m_t$ is bounded.
- In case 3 redemption bounds $P_t\le1/\kappa$, hence $m_t=M_t/P_t\ge\kappa M_0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Maurice Obstfeld and Kenneth Rogoff, Speculative hyperinflations in maximizing models: can we rule them out?, Journal of Political Economy 91(4), 675-687, 1983: [doi:10.1086/261171](https://doi.org/10.1086/261171)
