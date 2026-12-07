# Second-moment prevalence bound under replacement

This page concerns the mean-field SIS epidemic on a fixed network whose nodes are replaced at random Poisson times by newcomers with random infection probabilities. It answers how large the expected square of the aggregate function $V$ stays in the long run when the closed epidemic is stable, which also controls the variance of $V$.

**Closed-network model.** On a connected undirected graph with $n_0$ nodes and symmetric adjacency matrix $A$ with largest eigenvalue $\lambda_1$, the mean-field SIS model for infection probabilities $x(t) \in [0,1]^{n_0}$ is

$$
\dot x = (\beta A - \delta I)x - \beta X A x, \qquad X = \operatorname{diag}(x_1,\dots,x_{n_0}),
$$

with infection rate $\beta > 0$, recovery rate $\delta > 0$ and identity matrix $I$. The aggregate (Lyapunov) function is

$$
V(x) = \frac{1}{n_0}\|x\|^2 \in [0,1],
$$

where $\|\cdot\|$ is the Euclidean norm, and $V^2(x) = (V(x))^2$.

**Open-network approximation.** Model arrivals and departures of individuals at similar rates as *replacements* on a fixed graph. At the jump times of a homogeneous Poisson process of rate $\mu > 0$, a uniformly chosen node is assigned a fresh infection probability drawn from a continuous law $\Theta$ on $[0,1]$ with mean $m$ and variance $\sigma^2$. Its second moment is $\mathbb{E}[\Theta^2] = \sigma^2 + m^2$ and its fourth moment is $\mathbb{E}[\Theta^4]$. The graph is fixed at the Erdős–Rényi mean $\bar A = p(\mathbf 1\mathbf 1^\top - I)$, where $p$ is the edge probability and $\mathbf 1$ is the all-ones vector. So its largest eigenvalue is $\bar\lambda_1 = p(n_0 - 1)$. Rates are scaled as $\delta = \bar\delta$ and $\beta = \bar\beta/n_0$, with constants $\bar\delta > 0$ and $\bar\beta > 0$.

**Proposition.** Consider the open-network approximation above, with the closed epidemic below threshold, $\lambda_1\beta/\delta < 1$ (here $\bar\beta p(n_0-1) < n_0\bar\delta$), as in the first-moment bound. Under the same hypotheses, with $D = \mu + 2n_0\bar\delta - 2\bar\beta p(n_0 - 1)$,

$$
\limsup_{t\to\infty} \mathbb{E}[V^2(x(t))] \le \frac{\mu\,\mathbb{E}[\Theta^4]\,D + \mu^2\,\mathbb{E}[\Theta^2]\bigl(2\mathbb{E}[\Theta^2](n_0 - 1) + 1\bigr)}{2n_0 D^2} .
$$

## Depends on

- [Fast die-out, survival probability](../../../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Proof depends on

- [First-moment prevalence bound under replacement](first-moment-prevalence-bound-under-replacement.md)

## Proof sketch

Write $V^- = V(x(t^-))$ and $V^{2\pm} = V^2(x(t^\pm))$ for the values just before and just after a replacement. Apply Itô's formula for Poisson-driven equations to $V^2$, together with the jump bound $\mathbb{E}[V^{2+}] - \mathbb{E}[V^{2-}] \le -\frac{2}{n_0}\mathbb{E}[V^{2-}] + \frac{\mathbb{E}[\Theta^4]}{n_0^2} + \frac{2\mathbb{E}[\Theta^2]\,(n_0-1)+1}{n_0^2}\mathbb{E}[V^-]$. Between jumps $\frac{d}{dt}V^2 \le 4(\beta\bar\lambda_1 - \delta)V^2$, so $\frac{d}{dt}\mathbb{E}[V^2] \le -\frac{2D}{n_0}\mathbb{E}[V^2] + \frac{\mu}{n_0^2}\bigl(\mathbb{E}[\Theta^4] + (2\mathbb{E}[\Theta^2](n_0-1)+1)\,\mathbb{E}[V]\bigr)$. Inserting $\limsup_t\mathbb{E}[V] \le \mu\,\mathbb{E}[\Theta^2]/D$ from the first-moment bound gives the result.

## Sources

- Renato Vizuete, Paolo Frasca and Elena Panteley, "SIS Epidemics on Open Networks: A Replacement-Based Approximation", in *2024 European Control Conference (ECC)*, IEEE, 2024, 1602–1608, <https://doi.org/10.23919/ecc64448.2024.10591224>. Preprint version: arXiv:2403.16727 (2024), Proposition 4, <https://doi.org/10.48550/arXiv.2403.16727>.
