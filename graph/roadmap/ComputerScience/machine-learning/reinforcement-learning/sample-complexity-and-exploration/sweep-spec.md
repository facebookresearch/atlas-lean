# Ridge estimates and optimistic values in the sweep of LSVI-UCB

Let $\phi$ be a feature map
from $S \times A$ into the Euclidean space $\mathbb{R}^\iota$ of a finite type $\iota$, let
$r_h$ ($h < H$) be rewards, $\lambda \in \mathbb{R}$, $(\beta_k)_k$ bonus multipliers and
$\omega$ a history, $\omega(\tau, h) = (x^\tau_h, a^\tau_h)$, and let $\Lambda^k_h$,
$w^k_h$ and $Q^k_h$ be the Gram matrices, the weights and the optimistic action values of
LSVI-UCB, with $\phi^\tau_h = \phi(x^\tau_h, a^\tau_h)$ and the regression targets
$y^k_h(\tau) = r_h(x^\tau_h, a^\tau_h) + \sup_{b} Q^k_{h+1}(x^\tau_{h+1}, b)$. Episodes and
stages are numbered from $0$.

1. In the first episode the sums are empty: $\Lambda^0_h = \lambda I$ and $w^0_h = 0$ for every
   stage $h < H$.
2. Let $X$ be the matrix with the rows $(\phi^\tau_h)^{\mathsf T}$, $\tau < k$, and
   $y_\tau = y^k_h(\tau)$. For every $\lambda$, $\Lambda^k_h = X^{\mathsf T} X + \lambda I$, the
   weights $w^k_h$ are the ridge estimate $(X^{\mathsf T} X + \lambda I)^{-1} X^{\mathsf T} y$ (the
   inverse of a singular matrix being $0$), and the ridge objective is
   $R(w) = \sum_{\tau < k} (y^k_h(\tau) - w^{\mathsf T} \phi^\tau_h)^2 + \lambda \lVert w
   \rVert_2^2$. If $\lambda > 0$, then $\Lambda^k_h$ is positive definite and $w^k_h$ is the unique
   minimizer of $R$ over $w \in \mathbb{R}^\iota$.
3. The optimistic action values need not be linear in the features: if $\lambda > 0$,
   $\beta_0 > 0$, $h < H$ and $\phi(x', a') = -\phi(x, a) \ne 0$ for two pairs, then no
   $\theta \in \mathbb{R}^\iota$ has $Q^0_h(z) = \langle \phi(z), \theta \rangle$ for all pairs $z$.
4. The values $Q^k$ of episode $k$ depend only on the episodes before $k$: two histories that
   agree on every episode $\tau < k$ give the same $Q^k$. In particular they do not depend on the
   initial state $x^k_0$ of episode $k$, which the source receives before the sweep.
5. They depend on the history only through the feature vectors $\phi(x^\tau_h, b)$ of all actions
   $b$ at the states of the stages $h < H$ of the episodes $\tau < k$, the actions $a^\tau_h$ taken
   there and the rewards $r_h(x^\tau_h, a^\tau_h)$, and on the pair $z$ only through $\phi(z)$:
   for another history $\omega'$ on a state space $S'$, with features $\phi'$ and rewards $r'$, that
   agrees with $\omega$ on these, $Q'^k_h(z') = Q^k_h(z)$ whenever $\phi'(z') = \phi(z)$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1 and the discussion of Section 3 (for $k = 1$, $\Lambda_h \leftarrow \lambda I$ and $w_h \leftarrow 0$; the update of $w_h$ solves the regularized least-squares problem), and the remark after Theorem 3.1 on the data the algorithm stores.
