# Larger long-run growth rate implies higher rank

This page compares two inherited strategies through their long-run average per-capita growth rates. It asks what an ordering of these rates tells us about which strategy is fitter in long-term competition in a self-reproducing population.

**Setting.** Inherited strategies $v$ range over a compact subset of a metric space $V$ with a Borel measure. The abundance $\rho(v,t) \ge 0$ of strategy $v$ at time $t$ is a continuous function of $v$ and $t$. The total population is uniformly bounded, and inheritance is clonal ($\rho(v, t_0) = 0$ implies $\rho(v,t) = 0$ for $t > t_0$).

**Ranking order.** Strategy $v$ is fitter than $w$, written $v \succ w$, if $\rho(w', t)/\rho(v', t) \to 0$ as $t \to \infty$ uniformly for $v'$, $w'$ in neighbourhoods of $v$, $w$.

**Long-run average per-capita rates.** For a strategy $v$, the long-run average per-capita rate is

$$R_v = \lim_{T\to\infty}\frac1T\int_0^T \frac{\partial_t\rho(v,t)}{\rho(v,t)}\,dt .$$

These rates exist uniformly when this limit exists and the convergence is uniform in $v \in V$.

**Theorem.** If the long-run average per-capita rates $R_v$ exist uniformly, then $R_v > R_w$ implies $v \succ w$ (the converse need not hold).

## Sources

- S. K. Sandhu, A. Morozov, O. Kuzenkov, "Revealing evolutionarily optimal strategies in self-reproducing systems via a new computational approach", Bulletin of Mathematical Biology 81 (2019) 4701–4725, Sect. 2.1: eq. (3) and the remark after it (credited there to Kuzenkov and Ryabova 2015a), <https://doi.org/10.1007/s11538-019-00663-4>, PMCID: PMC6874526.
