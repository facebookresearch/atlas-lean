# Full range of the mRNA fold change across stages

This page concerns the ratio of the mean mRNA numbers in the late and early cell-cycle stages when the transcription kinetics are the same in both stages. It asks which values this fold change can take, given that the gene copy number doubles at replication.

**Model.** A cell alternates between stage $S_1$ (from division until the gene is replicated) and stage $S_2$ (from replication until the next division), with exponentially distributed durations of rates $\kappa_1 > 0$ and $\kappa_2 > 0$. In stage $S_i$ ($i = 1, 2$) each gene copy follows the two-state promoter model: it turns from OFF to ON at the activation rate $\lambda_i > 0$ and from ON to OFF at the inactivation rate $\gamma_i > 0$, it produces mRNA at the transcription rate $\nu_i > 0$ while active, and each mRNA is degraded at rate $\delta_i > 0$. Stage $S_1$ has one gene copy and stage $S_2$ two independent copies; every stage starts with all copies OFF, and at the end of $S_2$ each mRNA goes to the tracked daughter independently with probability $1/2$.

**Fold change.** Let $M(t)$ be the mRNA number of a cell at time $t$. Let $m_1^*$ be the stationary (large-$t$ limit) mean of $M(t)$ over cells in stage $S_1$, and let $m_2^*$ be the stationary mean of $M(t)$ over cells in stage $S_2$. The fold change is $r^* = m_2^*/m_1^*$.

**Stage-independent kinetics.** Suppose $\nu_i = \nu$, $\delta_i = \delta$, $\lambda_i = \lambda$, $\gamma_i = \gamma$ for $i = 1,2$, and write $a = \lambda + \gamma$. Then
$$r^* = \frac{2(\delta + \kappa_1)(a + \kappa_1) + \kappa_2(a + \kappa_2)}{\kappa_1(a + \kappa_1) + (\delta + \kappa_2)(a + \kappa_2)}.$$
Parameters are admissible when $\kappa_1$, $\kappa_2$, $\lambda$, $\gamma$, $\nu$ and $\delta$ are all positive.

**Theorem.** Assume stage-independent kinetics. For every $C > 0$ there are admissible parameters with $r^* = C$: doubling the gene dosage does not constrain the fold change.

## Expansion

The theorem is shown by explicit parameter choices on the ranges $C \le 1$, $(1, 3/2]$, $(3/2, 2)$, $C \ge 2$; for instance $C \le 1$ is attained with $a = \kappa_1$, $\kappa_2 = 4\kappa_1/C$ and a suitable $\delta > 0$. The OFF-reset at stage boundaries and partitioning at division are what decouple the observed ratio from the gene copy number.

## Sources

- Q. Sun, F. Jiao, G. Lin, J. Yu, M. Tang, "The nonlinear dynamics and fluctuations of mRNA levels in cell cycle coupled transcription", *PLoS Computational Biology* (2019), Theorem 3, <https://doi.org/10.1371/journal.pcbi.1007017> (PMC6508750).
