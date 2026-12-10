# Stationary mean mRNA levels in cell-cycle stages

This page concerns a two-state model of transcription coupled to a two-stage cell cycle, with gene doubling at replication and random partitioning of mRNA at division. It answers the question of the steady-state mean mRNA number of a cell in each stage and in the whole population.

**Model.** A cell alternates between stage $S_1$ (from division until the gene is replicated) and stage $S_2$ (from replication until the next division), with exponentially distributed durations of rates $\kappa_1 > 0$ and $\kappa_2 > 0$. In stage $S_i$ ($i = 1, 2$) each gene copy follows the two-state promoter model: it turns from OFF to ON at the activation rate $\lambda_i > 0$ and from ON to OFF at the inactivation rate $\gamma_i > 0$, it produces mRNA at the transcription rate $\nu_i > 0$ while active, and each mRNA is degraded at rate $\delta_i > 0$. So $\nu_1$ is the transcription rate of an active copy in $S_1$, and $\nu_2$ is the transcription rate of an active copy in $S_2$. Stage $S_1$ has one gene copy and stage $S_2$ two independent copies; every stage starts with all copies OFF, and at the end of $S_2$ each mRNA goes to the tracked daughter independently with probability $1/2$.

**Notation.** Let $M(t)$ be the mRNA number of a cell at time $t$. Let $m^*$ be the stationary population mean, that is, the limit of $\mathbb E[M(t)]$ as $t \to \infty$. Let $m_1^*$ be the stationary mean mRNA number of cells in stage $S_1$, and let $m_2^*$ be the stationary mean mRNA number of cells in stage $S_2$. Let $D = \bigl[2(\delta_1 + \kappa_1)(\delta_2 + \kappa_2) - \kappa_1\kappa_2\bigr]\,(\lambda_1 + \gamma_1 + \kappa_1)(\lambda_2 + \gamma_2 + \kappa_2)$.

**Theorem.** The stationary mean mRNA numbers within the two stages are
$$m_1^* = \frac{2\nu_1\lambda_1(\delta_2 + \kappa_2)(\lambda_2 + \gamma_2 + \kappa_2) + 2\nu_2\lambda_2\kappa_1(\lambda_1 + \gamma_1 + \kappa_1)}{D},$$
$$m_2^* = \frac{2\nu_1\lambda_1\kappa_2(\lambda_2 + \gamma_2 + \kappa_2) + 4\nu_2\lambda_2(\delta_1 + \kappa_1)(\lambda_1 + \gamma_1 + \kappa_1)}{D},$$
and the population mean is $m^* = m_1^*\,\kappa_2/(\kappa_1 + \kappa_2) + m_2^*\,\kappa_1/(\kappa_1 + \kappa_2)$.

## Expansion

Writing the master equation for the joint process (stage, promoter states, mRNA count) and taking first moments gives a closed linear system: in stage $S_i$ the mean $m$ obeys $\dot m = \nu_i\,\mathbb E[\text{active copies}] - \delta_i m$, entering $S_2$ preserves $m$, and leaving $S_2$ halves it. Solving the stationary equations, with the promoter reset to OFF at each stage start (which introduces the factors $\lambda_i + \gamma_i + \kappa_i$), yields $m_1^*, m_2^*$.

## Sources

- Q. Sun, F. Jiao, G. Lin, J. Yu, M. Tang, "The nonlinear dynamics and fluctuations of mRNA levels in cell cycle coupled transcription", *PLoS Computational Biology* (2019), Theorem 1, <https://doi.org/10.1371/journal.pcbi.1007017> (PMC6508750).
