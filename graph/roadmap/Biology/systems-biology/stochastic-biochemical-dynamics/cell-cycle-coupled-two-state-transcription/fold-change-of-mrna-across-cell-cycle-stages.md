# Fold change of mRNA across cell-cycle stages

**Model.** A cell alternates between stage $S_1$ (from division until the gene is replicated) and stage $S_2$ (from replication until the next division), with exponentially distributed durations of rates $\kappa_1 > 0$ and $\kappa_2 > 0$. In stage $S_i$ each gene copy follows the two-state promoter model: activation rate $\lambda_i > 0$, inactivation rate $\gamma_i > 0$, transcription at rate $\nu_i > 0$ while active, and mRNA degradation at rate $\delta_i > 0$. Stage $S_1$ has one gene copy and stage $S_2$ two independent copies; every stage starts with all copies OFF, and at the end of $S_2$ each mRNA goes to the tracked daughter independently with probability $1/2$.

**Stationary means.** In the stationary first-moment formulation, write $A_i = \lambda_i + \gamma_i + \kappa_i$. The two conditional means and the population mean are the unique solution of

$$A_1\bigl(2(\delta_1+\kappa_1)m_1^*-\kappa_1m_2^*\bigr)=2\nu_1\lambda_1,\qquad A_2\bigl((\delta_2+\kappa_2)m_2^*-\kappa_2m_1^*\bigr)=2\nu_2\lambda_2,$$

$$(\kappa_1+\kappa_2)m^*=\kappa_2m_1^*+\kappa_1m_2^*.$$

Let $D = \bigl[2(\delta_1 + \kappa_1)(\delta_2 + \kappa_2) - \kappa_1\kappa_2\bigr]\,(\lambda_1 + \gamma_1 + \kappa_1)(\lambda_2 + \gamma_2 + \kappa_2)$. The stationary mean mRNA numbers within the two stages are

$$m_1^* = \frac{2\nu_1\lambda_1(\delta_2 + \kappa_2)(\lambda_2 + \gamma_2 + \kappa_2) + 2\nu_2\lambda_2\kappa_1(\lambda_1 + \gamma_1 + \kappa_1)}{D},$$

$$m_2^* = \frac{2\nu_1\lambda_1\kappa_2(\lambda_2 + \gamma_2 + \kappa_2) + 4\nu_2\lambda_2(\delta_1 + \kappa_1)(\lambda_1 + \gamma_1 + \kappa_1)}{D},$$

and the population mean is $m^* = m_1^*\,\kappa_2/(\kappa_1 + \kappa_2) + m_2^*\,\kappa_1/(\kappa_1 + \kappa_2)$. The fold change $r^* = m_2^*/m_1^*$ involves all ten parameters.

**Stage-independent kinetics.** Suppose $\nu_i = \nu$, $\delta_i = \delta$, $\lambda_i = \lambda$, $\gamma_i = \gamma$ for $i = 1,2$, and write $a = \lambda + \gamma$. Then

$$r^* = \frac{2(\delta + \kappa_1)(a + \kappa_1) + \kappa_2(a + \kappa_2)}{\kappa_1(a + \kappa_1) + (\delta + \kappa_2)(a + \kappa_2)}.$$

1. **Full range.** For every $C > 0$ there are admissible parameters with $r^* = C$: doubling the gene dosage does not constrain the fold change.
2. **Dependence on $\kappa_1$.** As $\kappa_1$ increases from $0$ to $\infty$, $r^*$ increases from a value below $2$ to a unique maximum and then decreases to $2$; moreover $r^* > 2$ iff $\kappa_1 > \kappa_2 + \dfrac{\kappa_2(\kappa_2 + a)}{2\delta}$.
3. **Dependence on $\kappa_2$.** As $\kappa_2$ increases from $0$ to $\infty$, $r^*$ decreases from a value above $2$ to a unique minimum and then increases to $1$; moreover $r^* < 1$ iff $\kappa_2 > a + 2\kappa_1 + \dfrac{\kappa_1(a + \kappa_1)}{\delta}$.
4. If $\kappa_1 \le \kappa_2$, then $r^* < 2$; for fixed $\kappa_2$, $\delta$, $a$ the supremum of $r^*$ over $\kappa_1 \in (0, \kappa_2]$ is strictly less than $2$. No bound below $2$ is uniform in all parameters: for $\kappa_1 = \kappa_2 = \kappa$, $r^* = (2\delta + 3\kappa)/(\delta + 2\kappa) \to 2$ as $\delta \to \infty$.

## Sources

- Q. Sun, F. Jiao, G. Lin, J. Yu, M. Tang, "The nonlinear dynamics and fluctuations of mRNA levels in cell cycle coupled transcription", *PLoS Computational Biology* (2019), Results (model assumptions i–v, Theorems 1–4, Eqs. (30)–(32), (42)–(47)), <https://doi.org/10.1371/journal.pcbi.1007017> (PMC6508750).
- The balance equations uniquely characterising the stationary means are derived here, as are the diagonal formula, its limit as $\delta \to \infty$ and the absence of a uniform upper bound below $2$.
