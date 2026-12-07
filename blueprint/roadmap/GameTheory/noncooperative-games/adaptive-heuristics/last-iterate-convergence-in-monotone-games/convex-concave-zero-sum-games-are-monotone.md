# Convex-concave zero-sum games are monotone

This page treats two-player zero-sum continuous games. In these games, the payoff is convex in one player's action and concave in the other player's action. The page asks whether such a game is monotone in the sense of its gradient operator.

A two-player zero-sum game with convex-concave payoff is a continuous game with $m = 2$ players. The players have nonempty compact convex action sets $\mathcal{X}_1 \subseteq \mathbb{R}^{d_1}$ and $\mathcal{X}_2 \subseteq \mathbb{R}^{d_2}$. Their costs are $f_1(x_1, x_2) = f(x_1, x_2)$ and $f_2(x_1, x_2) = -f(x_1, x_2)$, where the payoff $f$ is continuously differentiable, convex in $x_1$ and concave in $x_2$. Its gradient operator is $F(x) = \bigl(\nabla_{x_1} f_1(x), \nabla_{x_2} f_2(x)\bigr) = \bigl(\nabla_{x_1} f(x), -\nabla_{x_2} f(x)\bigr)$ on $\mathcal{Z} = \mathcal{X}_1 \times \mathcal{X}_2$. The game is monotone if $\langle F(x) - F(y), x - y \rangle \ge 0$ for all $x, y \in \mathcal{Z}$, where $\langle \cdot, \cdot \rangle$ is the Euclidean inner product.

**Proposition.** Two-player zero-sum games with convex-concave payoffs are monotone.

## Depends on

- [Smooth monotone game](smooth-monotone-game.md)

## Proof depends on

None.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228. The result is stated in the Preliminaries section, paragraph "Min-Max Saddle Points".
