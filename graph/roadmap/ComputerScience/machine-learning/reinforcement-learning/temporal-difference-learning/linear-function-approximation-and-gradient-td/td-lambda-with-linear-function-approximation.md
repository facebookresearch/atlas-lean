# Convergence of TD(lambda) with linear function approximation

On-policy TD(lambda) with linear features converges almost surely to the solution of the projected lambda-Bellman equation, whose error is within (1 - lambda gamma)/(1 - gamma) of the best linear approximation.

**Theorem (TD($\lambda$) with linear function approximation).** Let $(i_t)_{t \ge 0}$ be an irreducible aperiodic Markov chain on a finite state space with transition matrix $P$ and stationary distribution $\pi$, bounded rewards $g(i, j)$, expected one-step reward $\bar g$, discount $\gamma \in [0, 1)$ and value function $J^* = \sum_{k \ge 0} \gamma^k P^k \bar g$. Let $\Phi$ be a feature matrix with linearly independent columns, $D = \operatorname{diag}(\pi)$, $\|v\|_D = \sqrt{v^\top D v}$, and $\Pi = \Phi (\Phi^\top D \Phi)^{-1} \Phi^\top D$. For $\lambda \in [0, 1)$ define

$$
T^{(\lambda)} J = (1 - \lambda) \sum_{m=0}^{\infty} \lambda^m \Bigl( \sum_{k=0}^{m} \gamma^k P^k \bar g + \gamma^{m+1} P^{m+1} J \Bigr),
$$

a convergent series because $\gamma \lambda < 1$, and set $T^{(1)} J = J^*$ for all $J$, which is the limit of $T^{(\lambda)} J$ as $\lambda \uparrow 1$. For $\lambda \in [0, 1]$, TD($\lambda$) updates

$$
r_{t+1} = r_t + \alpha_t d_t z_t, \qquad d_t = g(i_t, i_{t+1}) + \gamma \phi(i_{t+1})^\top r_t - \phi(i_t)^\top r_t, \qquad z_t = \sum_{k=0}^{t} (\gamma\lambda)^{t-k} \phi(i_k),
$$

with deterministic step sizes $\alpha_t > 0$ satisfying $\sum_t \alpha_t = \infty$ and $\sum_t \alpha_t^2 < \infty$. Then $r_t$ converges almost surely to the unique $r^*$ with

$$
\Phi r^* = \Pi \, T^{(\lambda)}(\Phi r^*) ,
$$

and

$$
\| \Phi r^* - J^* \|_D \le \frac{1 - \lambda\gamma}{1 - \gamma} \, \| \Pi J^* - J^* \|_D .
$$

For $\lambda = 1$ this says $\Phi r^* = \Pi J^*$, the best approximation in $\|\cdot\|_D$. Sampling states from a distribution other than $\pi$ can make the iteration diverge.

## Expansion

The proof shows that $\Pi T^{(\lambda)}$ is a contraction in $\|\cdot\|_D$ with modulus $\gamma(1 - \lambda)/(1 - \gamma\lambda)$, because $P$ is nonexpansive in the stationary norm, which for $\lambda = 1$ degenerates to a constant map; and that the expected update direction $A r + b$ has a negative definite $A$ in the $D$-inner product for every $\lambda \in [0, 1]$. A stochastic-approximation theorem for Markov noise with eligibility traces then gives almost-sure convergence, and the error bound follows from the contraction and the triangle inequality. Pages needed: nonexpansiveness of $P$ in $\|\cdot\|_D$, the $\lambda$-return operator and its contraction, negative definiteness of the steady-state matrix $A$, the Markov-noise stochastic-approximation theorem, and the error bound.

## Depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Proof depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Sources

- J. N. Tsitsiklis and B. Van Roy, *An analysis of temporal-difference learning with function approximation*, IEEE Transactions on Automatic Control 42(5), 674-690, 1997, Theorem 1. <https://doi.org/10.1109/9.580874>
