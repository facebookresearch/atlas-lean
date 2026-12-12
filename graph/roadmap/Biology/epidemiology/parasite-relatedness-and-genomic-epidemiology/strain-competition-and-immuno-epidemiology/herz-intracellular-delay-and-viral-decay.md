# Herz et al. intracellular delay and viral decay rates

With an intracellular delay $\tau$ between infection and virion production, a drug that blocks all new infections leaves viral load constant for time $\tau$ and then produces the same two-exponential decay as without delay, shifted by $\tau$, so ignoring the delay biases clearance estimates.

Let infected cells become productive a fixed time $\tau\ge 0$ after infection, productive cells $I$ die at rate $\delta>0$ and produce virions at rate $p>0$, and virions $V$ are cleared at rate $c>0$ with $c\ne\delta$. Before $t=0$ the system is at steady state with $V(0)=V_0$, constant target cells and $cV_0=pI(0)$; at $t=0$ a drug blocks all new infections (cells infected before $0$ still become productive).

**Theorem (Herz, Bonhoeffer, Anderson, May and Nowak, 1996).** Under the hypotheses above, $V(t)=V_0$ for $0\le t\le\tau$, and

$$
V(t)=V_0\,\frac{c\,e^{-\delta(t-\tau)}-\delta\,e^{-c(t-\tau)}}{c-\delta},\qquad t\ge\tau .
$$

Fitting the delay-free formula ($\tau=0$) to data generated with $\tau>0$ underestimates the decay rates, so a positive delay forces larger estimates of $c$ and $\delta$ to fit the observed shoulder.

## Depends on

None.

## Proof depends on

- [Viral load decay under fully suppressive therapy](../../treatment-resistance-and-immune-escape/within-host-viral-dynamics/viral-load-decay-under-fully-suppressive-therapy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Virus dynamics model with fixed intracellular delay and its pre-treatment steady state.
2. Infected-cell influx continuing at the steady rate on $[0,\tau]$ and the explicit post-therapy solution.
3. Consequences for estimating virion and infected-cell lifespans.

## Sources

- [A. V. M. Herz, S. Bonhoeffer, R. M. Anderson, R. M. May and M. A. Nowak, *Viral dynamics in vivo: limitations on estimates of intracellular delay and virus decay.*, Proceedings of the National Academy of Sciences USA 93 (1996), 7247-7251](https://doi.org/10.1073/pnas.93.14.7247)
