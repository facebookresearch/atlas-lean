# Fold change dependence on stage transition rates

This page concerns the ratio of the mean mRNA numbers in the late and early cell-cycle stages when the transcription kinetics are the same in both stages. It asks how this fold change varies with the two stage transition rates, and when it lies above 2 or below 1.

**Model.** A cell alternates between stage $S_1$ (from division until the gene is replicated) and stage $S_2$ (from replication until the next division), with exponentially distributed durations of rates $\kappa_1 > 0$ and $\kappa_2 > 0$. In stage $S_i$ ($i = 1, 2$) each gene copy follows the two-state promoter model: it turns from OFF to ON at the activation rate $\lambda_i > 0$ and from ON to OFF at the inactivation rate $\gamma_i > 0$, it produces mRNA at the transcription rate $\nu_i > 0$ while active, and each mRNA is degraded at rate $\delta_i > 0$. Stage $S_1$ has one gene copy and stage $S_2$ two independent copies; every stage starts with all copies OFF, and at the end of $S_2$ each mRNA goes to the tracked daughter independently with probability $1/2$.

**Fold change.** Let $M(t)$ be the mRNA number of a cell at time $t$. Let $m_1^*$ be the stationary (large-$t$ limit) mean of $M(t)$ over cells in stage $S_1$, and let $m_2^*$ be the stationary mean of $M(t)$ over cells in stage $S_2$. The fold change is $r^* = m_2^*/m_1^*$.

**Stage-independent kinetics.** Suppose $\nu_i = \nu$, $\delta_i = \delta$, $\lambda_i = \lambda$, $\gamma_i = \gamma$ for $i = 1,2$, and write $a = \lambda + \gamma$. Then
$$r^* = \frac{2(\delta + \kappa_1)(a + \kappa_1) + \kappa_2(a + \kappa_2)}{\kappa_1(a + \kappa_1) + (\delta + \kappa_2)(a + \kappa_2)}.$$

**Theorem.** Assume stage-independent kinetics. (a) As $\kappa_1$ increases from $0$ to $\infty$, $r^*$ increases from a value below $2$ to a unique maximum and then decreases to $2$; moreover $r^* > 2$ iff $\kappa_1 > \kappa_2 + \dfrac{\kappa_2(\kappa_2 + a)}{2\delta}$. (b) As $\kappa_2$ increases from $0$ to $\infty$, $r^*$ decreases from a value above $2$ to a unique minimum and then increases to $1$; moreover $r^* < 1$ iff $\kappa_2 > a + 2\kappa_1 + \dfrac{\kappa_1(a + \kappa_1)}{\delta}$. (c) If $\kappa_1 \le \kappa_2$, then $r^* < 2$; for fixed $\kappa_2$, $\delta$, $a$ the supremum of $r^*$ over $\kappa_1 \in (0, \kappa_2]$ is strictly less than $2$. No bound below $2$ is uniform in all parameters: for $\kappa_1 = \kappa_2 = \kappa$, with $\kappa > 0$ the common stage transition rate, $r^* = (2\delta + 3\kappa)/(\delta + 2\kappa) \to 2$ as $\delta \to \infty$.

## Expansion

With stage-independent kinetics, the threshold conditions in (a)–(b) are equivalent to the polynomial inequalities $2\delta(a + \kappa_1) > 2\delta(a + \kappa_2) + \kappa_2(a + \kappa_2)$ and $(2\delta + \kappa_1)(a + \kappa_1) < \delta(a + \kappa_2)$ obtained by cross-multiplying. The limits follow by comparing leading terms: $r^* \to 2$ as $\kappa_1 \to \infty$ and $r^* \to 1$ as $\kappa_2 \to \infty$.

## Sources

- Q. Sun, F. Jiao, G. Lin, J. Yu, M. Tang, "The nonlinear dynamics and fluctuations of mRNA levels in cell cycle coupled transcription", *PLoS Computational Biology* (2019), Theorem 4 (a), (b) and Discussion, <https://doi.org/10.1371/journal.pcbi.1007017> (PMC6508750).
