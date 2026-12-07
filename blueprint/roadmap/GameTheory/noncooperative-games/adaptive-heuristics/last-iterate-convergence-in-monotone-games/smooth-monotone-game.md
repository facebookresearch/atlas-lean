# Smooth monotone game

This page defines when a continuous game with smooth costs is called monotone and when it is called $L$-smooth. Both notions are stated through the gradient operator that collects each player's gradient of its own cost.

A continuous game has players $i = 1, \dots, m$ with nonempty compact convex action sets $\mathcal{X}_i \subseteq \mathbb{R}^{d_i}$ and continuously differentiable convex-in-own-action costs $f_i(x_i, x_{-i})$. Here $x_{-i}$ is the vector of actions of all players other than $i$. Its gradient operator is $F(x) = \bigl(\nabla_{x_1} f_1(x), \dots, \nabla_{x_m} f_m(x)\bigr)$ on $\mathcal{Z} = \prod_i \mathcal{X}_i$. In this page, $\langle \cdot, \cdot \rangle$ is the Euclidean inner product, $\lVert \cdot \rVert$ is the Euclidean norm, and $L \ge 0$ is a constant.

**Definition.** The game is monotone if $\langle F(x) - F(y), x - y \rangle \ge 0$ for all $x, y \in \mathcal{Z}$, and $L$-smooth if $\lVert F(x) - F(y) \rVert \le L \lVert x - y\rVert$. A game that is both monotone and $L$-smooth is a smooth monotone game.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228. Monotone games are defined in the Preliminaries section, paragraph "Equilibria of Monotone Games". Lipschitz operators are introduced in the Introduction.
