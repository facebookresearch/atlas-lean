# Optimistic action values of LSVI-UCB

Let $H$ be the horizon, $\phi : S \times A \to
\mathbb{R}^\iota$ a feature map into the Euclidean space of a finite type $\iota$, $r_h : S \times
A \to \mathbb{R}$ the rewards of the stages $h = 0, \dots, H - 1$, $\lambda \in \mathbb{R}$,
$(\beta_k)_{k \in \mathbb{N}}$ bonus multipliers (a constant $\beta$ is the constant sequence),
and $\omega$ a history, $\omega(\tau, h) = (x^\tau_h, a^\tau_h)$, with episodes and stages
numbered from $0$ (episode $k$ and stage $h$ here are episode $k + 1$ and step $h + 1$ of the
source, and stage $H$ is its step $H + 1$). The backward sweep of episode $k$ gives the values
$Q^k_h(x, a) = 0$ for $h \ge H$ and, for $h = H - 1, \dots, 0$,

$$Q^k_h(x, a) = \min\Big\{ (w^k_h)^{\mathsf T} \phi(x, a)
  + \beta_k \big[\phi(x, a)^{\mathsf T} (\Lambda^k_h)^{-1} \phi(x, a)\big]^{1/2},\ H \Big\},$$



$$w^k_h = (\Lambda^k_h)^{-1} \sum_{\tau < k} \phi^\tau_h
  \Big[ r_h(x^\tau_h, a^\tau_h) + \sup_{b \in A} Q^k_{h+1}(x^\tau_{h+1}, b) \Big],$$

where $\Lambda^k_h = \lambda I + \sum_{\tau < k} \phi^\tau_h (\phi^\tau_h)^{\mathsf T}$ and
$\phi^\tau_h = \phi(x^\tau_h, a^\tau_h)$. Lean's conventions apply: the supremum over the
actions is their maximum when they are finitely many and at least one, and $0$ when there is
none; the inverse of a singular matrix is $0$; the square root of a negative number is $0$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1, lines 3–6.
