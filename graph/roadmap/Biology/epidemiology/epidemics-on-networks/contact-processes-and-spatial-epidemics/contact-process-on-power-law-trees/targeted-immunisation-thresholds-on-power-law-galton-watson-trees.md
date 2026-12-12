# Targeted immunisation thresholds for the contact process on power-law Galton–Watson trees

**Setting.** The contact process (SIS infection) on a locally finite graph: each infected vertex recovers at rate $1$ and infects each healthy neighbour at rate $\lambda > 0$. Let $G$ be a supercritical Galton–Watson tree whose offspring law $X$ satisfies $P(X \ge k) \sim c_\star k^{2-\tau}$ for some $c_\star > 0$ and power-law exponent $\tau > 2$, and start with only the root infected.

*Targeted immunisation* at level $T$ removes every vertex with more than $T$ offspring (together with its descendants); *truncation* replaces $X$ by $X\mathbf{1}_{X \le T}$. Write $P^T_{\mathrm{surv}}(\lambda)$ for the survival probability, with $T = T(\lambda) \to \infty$ as $\lambda \to 0$.

**Statement.** For all sufficiently small $\lambda$, and identically for immunisation and truncation:

1. If $\tau < 2.5$, with $\rho_c = \bigl((3-\tau)/((\tau-2)c_\star)\bigr)^{1/(3-\tau)}$ (for the survival half, also at $\tau = 2.5$), for $\rho_1 < \rho_c < \rho_2$: $P^T_{\mathrm{surv}}(\lambda) = 0$ when $T \le \rho_1\lambda^{-1/(3-\tau)}$, and $P^T_{\mathrm{surv}}(\lambda) = \Theta\bigl(\lambda^{(\tau-2)/(3-\tau)}\bigr)$ when $T \ge \rho_2\lambda^{-1/(3-\tau)}$.
2. If $\tau = 2.5$, there are $\rho_1,\rho_2 > 0$ with $P^T_{\mathrm{surv}} = 0$ for $T \le \rho_1\lambda^{-2}$ and $P^T_{\mathrm{surv}} = \Theta(\lambda)$ for $T \ge \rho_2\lambda^{-2}$.
3. If $\tau \in (2.5,3]$, for every $\delta > 0$ there are $\rho_1,\rho_2 > 0$ with $P^T_{\mathrm{surv}} = O\bigl(e^{-\lambda^{-2+\delta}}\bigr)$ for $T \le \rho_1\lambda^{-2}\log(1/\lambda)$, and $P^T_{\mathrm{surv}} = \Theta\bigl(\lambda^{2\tau-4}/\log^{\tau-2}(1/\lambda)\bigr)$ for $T \ge \rho_2\lambda^{-2}\log(1/\lambda)$.
4. If $\tau > 3$, for every $C > 0$ there are $\rho_1,\rho_2 > 0$ with $P^T_{\mathrm{surv}} = O(\lambda^{C})$ for $T \le \rho_1\lambda^{-2}\log^2(1/\lambda)$, and $P^T_{\mathrm{surv}} = \Theta\bigl(\lambda^{2\tau-4}/\log^{2\tau-4}(1/\lambda)\bigr)$ for $T \ge \rho_2\lambda^{-2}\log^2(1/\lambda)$.

In each item, the constants implicit in $\Theta$ and $O$, and in items 2–4 also $\rho_1$ and $\rho_2$, are fixed before $T$: they depend neither on $T$ nor on whether immunisation or truncation is used. How small $\lambda$ must be may depend on $T$ and on the intervention; each bound then holds at every such $\lambda$ at which $T(\lambda)$ satisfies its condition.

## Sources

- John Fernley and Emmanuel Jacob, "Targeted immunization thresholds for the contact process on power-law trees", Stochastic Processes and their Applications 176 (2024), 104425, <https://doi.org/10.1016/j.spa.2024.104425>; numbering as in arXiv:2312.04438: Section 1, main theorem and the claim on immunisation versus truncation; Proposition 4.1.
