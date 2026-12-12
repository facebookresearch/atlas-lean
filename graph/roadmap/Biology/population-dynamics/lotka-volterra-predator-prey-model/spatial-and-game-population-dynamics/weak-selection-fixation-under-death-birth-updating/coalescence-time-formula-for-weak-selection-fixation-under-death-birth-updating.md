# Coalescence-time formula for weak-selection fixation under death-Birth updating

**Setting.** Let $G$ be a connected, weighted, undirected graph on $N \ge 2$ vertices with weights $w_{ij} = w_{ji} \ge 0$ and no self-loops ($w_{ii} = 0$). Each vertex holds one haploid individual, mutant (fitness $r > 0$) or resident (fitness $1$). Under **death-Birth (dB) updating**, a uniformly random individual dies and a neighbour $j$ of the vacated vertex $i$ reproduces into it with probability proportional to (fitness) $\times\, w_{ij}$. A single mutant is placed at a uniformly random vertex, and $\rho_G(r)$ denotes the probability that mutants take over. For $r \ne 1$ let

$$c_N(r) = \frac{N-1}{N}\,\frac{1-r^{-1}}{1-r^{-(N-1)}}$$

be the complete-graph closed form.

**Random walks.** Let $w_i = \sum_j w_{ij}$, $p_{ij} = w_{ij}/w_i$ and $\pi_i = w_i/\sum_j w_j$. Let $\tau_{ij}$ solve the coalescence-time equations

$$\tau_{ij} = \begin{cases} 0, & i = j,\\ 1 + \tfrac12\sum_k \big(p_{ik}\tau_{jk} + p_{jk}\tau_{ik}\big), & i \ne j,\end{cases}$$

and let $\tau_i = 1 + \sum_j p_{ij}\tau_{ij}$ be the remeeting times.

**Theorem.** With $r = 1 + \delta$, as $\delta \to 0$,

$$\rho_G(1+\delta) = \frac1N + \delta\,\frac{N_{\mathrm{eff}} - 2}{2N} + O(\delta^2), \qquad N_{\mathrm{eff}} := \sum_{i} \pi_i\tau_i .$$

If $N_{\mathrm{eff}} > N$, there are $a < 1 < b$ such that $\rho_G(r) < c_N(r)$ for $a < r < 1$ and $\rho_G(r) > c_N(r)$ for $1 < r < b$. If $N_{\mathrm{eff}} < N$, there are $a < 1 < b$ such that $\rho_G(r) > c_N(r)$ for $a < r < 1$ and $\rho_G(r) < c_N(r)$ for $1 < r < b$.

## Remarks

The source's claims beyond the statement above.

- Eq. (1): "For dB updating on the complete graph $K_N$, a mutant of fitness $r$ has fixation probability" $\rho_{K_N}(r) = \frac{N-1}{N}\,\frac{1-r^{-1}}{1-r^{-(N-1)}}$; Eq. (4): "For the complete graph, Taylor expansion of Eq (1) yields" $\rho_{K_N}(1+\delta) = \frac1N + \delta\,\frac{N-2}{2N} + O(\delta^2)$.
- Eq. (5): "We let $\tau_{ij}$ denote the expected time to coalescence from initial vertices $i$ and $j$. These coalescence times can be determined from the following system of equations".
- Eq. (7): "Remeeting times are related to coalescence times by [Eq. (6)] and obey the identity" $\sum_i \pi_i^2\tau_i = 1$, "which is an instance of Kac’s return time formula".
- Definition after Eq. (9): "We say $G$ is" "An amplifier of weak selection if $N_{\mathrm{eff}} > N$," "A suppressor of weak selection if $N_{\mathrm{eff}} < N$."
- Eq. (10): "solving Eq (5) for the star graph $S_n$, and applying Eqs (6) and (9), we obtain $\tau_H = \tau_L = N_{\mathrm{eff}} = 4n/(n + 1)$. Since the star graph has size $N = n + 1$, we find that the star is a suppressor of weak selection for all $n \ge 2$."

## Sources

- B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny, D. Parke, G. Lippner, Y. A. Dementieva, "Transient amplifiers of selection and reducers of fixation for death-Birth updating on graphs", PLoS Computational Biology 16 (2020) e1007529, Eqs. (1), (4)–(10) and S1 Appendix, <https://doi.org/10.1371/journal.pcbi.1007529>, PMCID PMC6968840.
