# Gram matrices of LSVI-UCB

Let $\phi : S \times A \to \mathbb{R}^\iota$ be a feature map
into the Euclidean space of a finite type $\iota$, let $\lambda \in \mathbb{R}$, and let $\omega$
be a history: $\omega(\tau, h) = (x^\tau_h, a^\tau_h)$ is the state and the action at stage $h$
of episode $\tau$, where episodes and stages are numbered from $0$ (episode $\tau$ and stage $h$
here are episode $\tau + 1$ and step $h + 1$ of the source). The Gram matrix of stage $h$ in
episode $k$ is

$$\Lambda^k_h = \lambda I + \sum_{\tau < k} \phi^\tau_h (\phi^\tau_h)^{\mathsf T},
  \qquad \phi^\tau_h = \phi(x^\tau_h, a^\tau_h),$$

the Gram matrix `ellipticalGram` of the vectors $\phi^\tau_h$ started at $\lambda I$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1, line 4.
