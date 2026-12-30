# First-moment prevalence bound under replacement

This page concerns the mean-field SIS epidemic on a fixed network whose nodes are replaced at random Poisson times by newcomers with random infection probabilities. This approximates an open network with similar arrival and departure rates. It answers how large the expected aggregate function $V$ stays in the long run when the closed epidemic is stable.

**Closed-network model.** On a connected undirected graph with $n_0$ nodes and symmetric adjacency matrix $A$ with largest eigenvalue $\lambda_1$, the mean-field SIS model for infection probabilities $x(t) \in [0,1]^{n_0}$ is

$$
\dot x = (\beta A - \delta I)x - \beta X A x, \qquad X = \operatorname{diag}(x_1,\dots,x_{n_0}),
$$

with infection rate $\beta > 0$, recovery rate $\delta > 0$ and identity matrix $I$. The aggregate (Lyapunov) function is

$$
V(x) = \frac{1}{n_0}\|x\|^2 \in [0,1],
$$

where $\|\cdot\|$ is the Euclidean norm.

**Open-network approximation.** Model arrivals and departures of individuals at similar rates as *replacements* on a fixed graph. At the jump times of a homogeneous Poisson process of rate $\mu > 0$, a uniformly chosen node is assigned a fresh infection probability drawn from a continuous law $\Theta$ on $[0,1]$ with mean $m$ and variance $\sigma^2$. The graph is fixed at the Erdős–Rényi mean $\bar A = p(\mathbf 1\mathbf 1^\top - I)$, where $p$ is the edge probability and $\mathbf 1$ is the all-ones vector. So its largest eigenvalue is $\bar\lambda_1 = p(n_0 - 1)$. Rates are scaled as $\delta = \bar\delta$ and $\beta = \bar\beta/n_0$, with constants $\bar\delta > 0$ and $\bar\beta > 0$.

**Theorem.** Consider the open-network approximation above. If the closed epidemic is below threshold, $\lambda_1\beta/\delta < 1$ (here $\bar\beta p(n_0-1) < n_0\bar\delta$), then

$$
\limsup_{t\to\infty} \mathbb{E}[V(x(t))] \le \frac{\mu(\sigma^2 + m^2)}{\mu + 2n_0\bar\delta - 2\bar\beta p(n_0 - 1)} .
$$

## Depends on

- [Fast die-out, survival probability](../../../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Proof depends on

- [Expected jump of V under uniform replacement](expected-jump-of-v-under-uniform-replacement.md)

## Remarks

The source's claims beyond the statement above. On the closed network, the disease-free equilibrium $x = 0$ is globally asymptotically stable if and only if $\lambda_1\beta/\delta < 1$ (Section II, Proposition 1, citing Lajmanovich and Yorke), and $V$ satisfies $\dot V \le 2(\beta\lambda_1 - \delta)V$, because $x^\top X A x \ge 0$ for $x \in [0,1]^{n_0}$ (Section II, Eq. (7)).

## Sources

- Renato Vizuete, Paolo Frasca and Elena Panteley, "SIS Epidemics on Open Networks: A Replacement-Based Approximation", in *2024 European Control Conference (ECC)*, IEEE, 2024, 1602–1608, <https://doi.org/10.23919/ecc64448.2024.10591224>. Preprint version: arXiv:2403.16727 (2024), Section II (closed-network model; Proposition 1; Eq. (7)), Section IV (replacement approximation), Theorem 1 (Section V), <https://doi.org/10.48550/arXiv.2403.16727>.
