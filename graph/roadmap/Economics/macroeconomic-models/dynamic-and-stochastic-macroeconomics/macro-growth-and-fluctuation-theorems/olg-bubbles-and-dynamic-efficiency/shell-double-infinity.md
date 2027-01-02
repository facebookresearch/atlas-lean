# Shell double-infinity failure of the first welfare theorem

With infinitely many dated goods and infinitely many consumers, competitive equilibria with complete date-zero markets need not be Pareto optimal; the first welfare theorem survives whenever the value of aggregate endowment is finite.

**Setting.** Use the trading structure of the [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md) with one good and one consumer per generation. Consumer $t\ge1$ has endowment $(2,1)$ at dates $t,t+1$ and utility $\log c^t_t+\log c^t_{t+1}$ for positive consumption. (The definition there asks for a utility that is continuous at zero; one gets one if $\log c$ is replaced by $c-1$ for $c<1$, which changes neither the demand nor the comparison below.) The initial old has endowment $1$ at date $1$ and utility $c^0_1$. All dated goods trade at date-zero prices $p_t>0$.

**Theorem (Shell 1971).**

1. With $p_t=2^{t-1}$ the autarkic allocation is a competitive equilibrium, and the allocation giving every consumer $t\ge1$ the bundle $(\tfrac32,\tfrac32)$ and the initial old $\tfrac32$ is feasible and strictly better for every consumer.
2. In any such exchange economy with locally nonsatiated preferences, a competitive equilibrium $(x,p)$ with $\sum_t p_t\cdot\omega_t<\infty$, where $\omega_t$ is the aggregate date-$t$ endowment, is Pareto optimal.

**Proof.** In part 1, at $p_{t+1}/p_t=2$ wealth is $4p_t$ and log demand is $c^t_t=2$, $c^t_{t+1}=1$, so autarky clears markets; $2\log\tfrac32>\log2$ and $\tfrac32>1$. Here $\sum_t 3p_t=\infty$. In part 2, a Pareto improvement $y$ costs each consumer at least as much at $p$ and some strictly more; summing these budget inequalities is legitimate because total value is finite, and it contradicts feasibility.

## Depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)

## Proof depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)

## Sources

- [Shell (1971), Notes on the Economics of Infinity, Journal of Political Economy 79(5), 1002-1011](https://doi.org/10.1086/259811)
