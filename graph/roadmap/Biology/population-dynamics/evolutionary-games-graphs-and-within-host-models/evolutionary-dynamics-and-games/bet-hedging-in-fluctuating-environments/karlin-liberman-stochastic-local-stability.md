# Karlin–Liberman stochastic local stability theorem

This node covers S. Karlin and U. Liberman's theorem (1974, 1975) establishing the exact criterion for stochastic local stability (almost-sure fixation vs. protection) of a boundary equilibrium in discrete-time genetic models with random temporal variation in selection intensities. Consider a biallelic diploid population with i.i.d. (or stationary ergodic) positive random relative fitnesses $(U_t, 1, V_t)$ in generation $t$, so near $p = 0$ the linearized allele-frequency recursion is $p_{t+1} \approx V_t^{-1} p_t$. Karlin and Liberman proved that the fixation state $p = 0$ is stochastically locally stable (for every $\varepsilon > 0$ there exists $\delta > 0$ such that $\mathbb{P}(\lim_{t\to\infty} p_t = 0 \mid p_0 < \delta) \ge 1 - \varepsilon$) if $\mathbb{E}[\log V_t] > 0$, and unstable (allele $A$ is protected in the sense that $p_t$ does not converge to $0$ with positive probability) if $\mathbb{E}[\log V_t] < 0$; they further analyzed the critical boundary $\mathbb{E}[\log V_t] = 0$ and the multiallelic and two-locus random-environment extensions.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of stochastic local stability and almost-sure protection for random difference equations on $[0, 1]$ and $\Delta^{n-1}$.
2. Proof of the Karlin–Liberman subcritical/supercritical dichotomy governed by the Lyapunov exponent $\gamma = -\mathbb{E}[\log V_t]$ using the strong law of large numbers and martingale/random-walk fluctuation bounds.
3. Analysis of the critical case $\mathbb{E}[\log V_t] = 0$ (null recurrence vs. boundary absorption depending on second-order curvature).

## Sources

- S. Karlin and U. Liberman, "Random temporal variation in selection intensities: case of large population size", *Theoretical Population Biology* 6 (1974), 355–382.
- S. Karlin and U. Liberman, "Random temporal variation in selection intensities: one-locus two-allele model", *Journal of Mathematical Biology* 2 (1975), 1–17.
