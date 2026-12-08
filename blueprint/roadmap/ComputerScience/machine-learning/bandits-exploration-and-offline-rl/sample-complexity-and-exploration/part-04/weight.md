# Weights of LSVI-UCB

With the notation of the optimistic action values $Q^k_h$ of
LSVI-UCB (feature map $\phi$, rewards $r_h$, $\lambda$, bonus multipliers $\beta_k$, history
$\omega(\tau, h) = (x^\tau_h, a^\tau_h)$, episodes and stages numbered from $0$), the weights of
stage $h < H$ in episode $k$ are

$$w^k_h = (\Lambda^k_h)^{-1} \sum_{\tau < k} y^k_h(\tau) \, \phi^\tau_h, \qquad
  y^k_h(\tau) = r_h(x^\tau_h, a^\tau_h) + \sup_{b \in A} Q^k_{h+1}(x^\tau_{h+1}, b),$$

with the Gram matrix $\Lambda^k_h = \lambda I + \sum_{\tau < k} \phi^\tau_h
(\phi^\tau_h)^{\mathsf T}$, $\phi^\tau_h = \phi(x^\tau_h, a^\tau_h)$ and $Q^k_H = 0$. Lean's
conventions apply: the supremum over the actions is their maximum when they are finitely many and
at least one, and $0$ when there is none; the inverse of a singular matrix is $0$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1, line 5.
