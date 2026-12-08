# Persistence in the infinite-variant SIR model

This page concerns an SIR epidemic model in which countably many pathogen variants compete for one host population. It asks how the susceptibles and the variants behave in the long run when the basic reproduction number of the pathogen is greater than one, both when the maximal fitness is attained by an initially present variant and when it is not.

**Model.** A host population with susceptibles $S(t)$ is infected by countably many pathogen variants $n \in \mathbb{N}$ with infected densities $I_n(t)$:

$$S'(t) = \Lambda - \theta S(t) - \sum_{k\ge0}\beta_k S(t) I_k(t), \qquad I_n'(t) = \beta_n S(t) I_n(t) - \gamma_n I_n(t),$$

with $S(0) = S_0 > 0$ and $(I_n(0)) = (I^0_n) \in \ell^1_+$, the set of non-negative summable real sequences with the norm $\|(a_n)\|_{\ell^1} = \sum_n |a_n|$. Here $\Lambda, \theta > 0$ are recruitment and natural death, and $0 < \beta_0 \le \beta_n \le \beta^\infty$, $0 < \gamma_0 \le \gamma_n \le \gamma^\infty$ are the transmission and recovery rates of variant $n$ (no mutation between variants). The fitness of variant $n$ is $\beta_n/\gamma_n$. The maximal fitness is $\alpha^*$, the supremum of the fitnesses of all variants. The basic reproduction number of the pathogen is $\mathcal{R}_0$, defined as $\Lambda/\theta$ times the maximal fitness:

$$\alpha^* = \sup_n \frac{\beta_n}{\gamma_n}, \qquad \mathcal{R}_0 = \frac{\Lambda}{\theta}\alpha^*.$$

Assume that $\alpha^*$ is approached by initially present variants ($I^0_{n_k} > 0$ with $\beta_{n_k}/\gamma_{n_k} \to \alpha^*$) and that the sequences $(\gamma_n)$ and $(\beta_n/\gamma_n)$ have finite $\omega$-limit sets (sets of limits of convergent subsequences). A variant is initially present when $I^0_n > 0$. A variant with $I^0_n = 0$ keeps $I_n(t) = 0$ for all $t$, so attainment of $\alpha^*$ counts only among initially present variants. A family of variants with fitness bounded away from $\alpha^*$ is a sequence of indices $(n_k)$ with $\sup_k \beta_{n_k}/\gamma_{n_k} < \alpha^*$; it dies out when $\limsup_{t\to\infty}\sum_k I_{n_k}(t) = 0$.

**Theorem.** If $\mathcal{R}_0 > 1$, then $S(t) \to 1/\alpha^*$ and: (i) if the maximum is attained by an initially present variant, $\beta_i/\gamma_i = \alpha^*$ for some $i$ with $I^0_i > 0$, then $I_n(t)$ converges in $\ell^1$ to $I^\infty_n = 0$ when $\beta_n/\gamma_n < \alpha^*$ and $I^\infty_n = e^{\tau\gamma_n} I^0_n$ when $\beta_n/\gamma_n = \alpha^*$, where $\tau \in \mathbb{R}$ is the unique solution of $\sum_{\{n: \beta_n/\gamma_n = \alpha^*\}} \gamma_n I^0_n e^{\tau\gamma_n} = \frac{\theta}{\alpha^*}(\mathcal{R}_0 - 1)$; (ii) if no initially present variant attains $\alpha^*$, that is $\beta_n/\gamma_n < \alpha^*$ for every $n$ with $I^0_n > 0$, then every $I_n(t) \to 0$ while $\liminf_t \sum_n I_n(t) > 0$: the infection persists by escaping to ever-fitter variants, and any family of variants with fitness bounded away from $\alpha^*$ dies out.

## Expansion

Each $I_n$ solves a linear equation, $I_n(t) = I^0_n \exp\big(\beta_n\int_0^t S - \gamma_n t\big) = I^0_n\exp\big(\gamma_n(\alpha_n\int_0^t S - t)\big)$ with $\alpha_n = \beta_n/\gamma_n$, so variants are ranked by fitness $\alpha_n$. Persistence forces $\int_0^t S \approx t/\alpha^* + \tau$, which kills every variant with $\alpha_n < \alpha^*$ exponentially, at a rate that becomes arbitrarily slow as $\alpha_n \to \alpha^*$; when the supremum is not attained the mass drifts to infinity in $n$. A Lyapunov functional $\sum_n I^*_n g(I_n/I^*_n) + S^* g(S/S^*)$, $g(x) = x - \ln x$, yields convergence to stationary states.

## Sources

- Jean-Baptiste Burie, Arnaud Ducrot and Quentin Griette, "Asymptotic behavior of an epidemic model with infinitely many variants", Journal of Mathematical Biology 87 (2023), 40, <https://doi.org/10.1007/s00285-023-01975-9>; numbering as in arXiv:2305.05699: Theorem 2.6.
