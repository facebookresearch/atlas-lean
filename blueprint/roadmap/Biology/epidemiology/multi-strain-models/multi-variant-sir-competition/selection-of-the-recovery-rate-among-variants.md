# Selection of the recovery rate among variants

This page concerns an SIR epidemic model in which countably many pathogen variants compete for one host population, the basic reproduction number exceeds one, and no variant attains the maximal fitness. It asks which recovery rates survive among the near-optimal variants and what the total infected population tends to.

**Model.** A host population with susceptibles $S(t)$ is infected by countably many pathogen variants $n \in \mathbb{N}$ with infected densities $I_n(t)$:

$$S'(t) = \Lambda - \theta S(t) - \sum_{k\ge0}\beta_k S(t) I_k(t), \qquad I_n'(t) = \beta_n S(t) I_n(t) - \gamma_n I_n(t),$$

with $S(0) = S_0 > 0$ and $(I_n(0)) = (I^0_n) \in \ell^1_+$, the set of non-negative summable real sequences. Here $\Lambda, \theta > 0$ are recruitment and natural death, and $0 < \beta_0 \le \beta_n \le \beta^\infty$, $0 < \gamma_0 \le \gamma_n \le \gamma^\infty$ are the transmission and recovery rates of variant $n$ (no mutation between variants). The fitness of variant $n$ is $\beta_n/\gamma_n$. The maximal fitness is $\alpha^*$, the supremum of the fitnesses of all variants. The basic reproduction number of the pathogen is $\mathcal{R}_0$, defined as $\Lambda/\theta$ times the maximal fitness:

$$\alpha^* = \sup_n \frac{\beta_n}{\gamma_n}, \qquad \mathcal{R}_0 = \frac{\Lambda}{\theta}\alpha^*.$$

Assume that $\alpha^*$ is approached by initially present variants ($I^0_{n_k} > 0$ with $\beta_{n_k}/\gamma_{n_k} \to \alpha^*$) and that the sequences $(\gamma_n)$ and $(\beta_n/\gamma_n)$ have finite $\omega$-limit sets (sets of limits of convergent subsequences). Let $\gamma^*$ be the largest limit of $\gamma_{n_k}$ along subsequences with $\beta_{n_k}/\gamma_{n_k} \to \alpha^*$. A family of near-optimal variants is a sequence of indices $(n_k)$ with $\sup_k \beta_{n_k}/\gamma_{n_k} = \alpha^*$; it vanishes when $\limsup_{t\to\infty}\sum_k I_{n_k}(t) = 0$.

**Proposition.** Assume $\mathcal{R}_0 > 1$. Assume every variant has $\beta_n/\gamma_n < \alpha^*$, and (Assumption 2.8 of the source) for every sufficiently small $\varepsilon > 0$ there are $\delta > 0$ and $m > 0$ such that, for every value $\alpha \in [\alpha^* - \delta, \alpha^*]$ taken by some $\beta_n/\gamma_n$, $\sum_{\{n:\ \beta_n/\gamma_n = \alpha,\ \gamma_n \ge \gamma^* - \varepsilon\}} I^0_n \ \ge\ m \sum_{\{n:\ \beta_n/\gamma_n = \alpha\}} I^0_n$. Then $\lim_{t\to\infty}\sum_n I_n(t) = \frac{\theta}{\alpha^*\gamma^*}(\mathcal{R}_0 - 1)$, and variants with $\sup_k \gamma_{n_k} < \gamma^*$ vanish: among near-optimal variants, the fastest-recovering ones win.

## Expansion

Each $I_n$ solves a linear equation, $I_n(t) = I^0_n \exp\big(\beta_n\int_0^t S - \gamma_n t\big) = I^0_n\exp\big(\gamma_n(\alpha_n\int_0^t S - t)\big)$ with $\alpha_n = \beta_n/\gamma_n$, so variants are ranked by fitness $\alpha_n$. At equilibrium $\sum_n\beta_n I_n = \theta(\mathcal{R}_0 - 1)$, and since $\beta_n \approx \alpha^*\gamma_n$ for surviving mass, total prevalence is set by the recovery rate the surviving mass concentrates on.

## Sources

- Jean-Baptiste Burie, Arnaud Ducrot and Quentin Griette, "Asymptotic behavior of an epidemic model with infinitely many variants", Journal of Mathematical Biology 87 (2023), 40, <https://doi.org/10.1007/s00285-023-01975-9>; numbering as in arXiv:2305.05699: Proposition 2.9.
