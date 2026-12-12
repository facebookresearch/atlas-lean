# Jones semi-endogenous growth rate

When the stock of ideas raises research productivity less than proportionally, sustained growth requires a growing research workforce, and the balanced growth rate of ideas is fixed by population growth and technology parameters alone, independent of the research share.

**Setting.** Ideas evolve as

$$
\dot A_t=\delta L_{A,t}^{\lambda}A_t^{\phi},\qquad A_0>0,
$$

with $\delta>0$, $0<\lambda\le1$ and $\phi<1$. Research labor is $L_{A,t}=s_RL_t$ with constant share $s_R\in(0,1)$, and population grows at rate $n\ge0$: $L_t=L_0e^{nt}$ with $L_0>0$.

**Theorem (Jones 1995).** The growth rate $g_t=\dot A_t/A_t$ converges, from every $A_0>0$, to

$$
g_A=\frac{\lambda n}{1-\phi},
$$

which does not depend on $s_R$ or $\delta$. If $n>0$, there is a unique balanced-growth trajectory for the given research-labor path, with $A_t^{1-\phi}=\delta(s_R L_0)^\lambda e^{\lambda n t}/g_A$; raising $s_R$ raises its level but not its growth rate. If $n=0$, growth tends to zero but there is no exact constant-growth trajectory with positive research labor.

## Depends on

- [Expanding-varieties R&D economy](expanding-varieties-r-and-d-economy.md)

## Proof depends on

None.

## Sources

- [Jones, R&D-based models of economic growth, Journal of Political Economy 103 (1995)](https://doi.org/10.1086/262002)
