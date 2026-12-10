# Variational inequality form of Nash equilibrium

This page asks which action profiles of a continuous game are Nash equilibria. The game has smooth costs, and each cost is convex in the player's own action. The answer is given in terms of the variational inequality defined by the game's gradient operator.

A continuous game has players $i = 1, \dots, m$ with nonempty compact convex action sets $\mathcal{X}_i \subseteq \mathbb{R}^{d_i}$ and continuously differentiable convex-in-own-action costs $f_i(x_i, x_{-i})$. Here $x_{-i}$ is the vector of actions of all players other than $i$. Its gradient operator is $F(x) = \bigl(\nabla_{x_1} f_1(x), \dots, \nabla_{x_m} f_m(x)\bigr)$ on $\mathcal{Z} = \prod_i \mathcal{X}_i$. In this page, $\langle \cdot, \cdot \rangle$ is the Euclidean inner product. A Nash equilibrium is an action profile $x^\star \in \mathcal{Z}$ such that $f_i(x^\star) \le f_i(x_i', x^\star_{-i})$ for every player $i$ and every $x_i' \in \mathcal{X}_i$.

**Theorem.** Let $x^\star \in \mathcal{Z}$. A point $x^\star$ is a Nash equilibrium iff it solves the variational inequality $\langle F(x^\star), x - x^\star\rangle \ge 0$ for all $x \in \mathcal{Z}$.

## Depends on

- [Mixed Nash equilibrium](../../nash-s-theorem/is-mixed-nash.md)

## Proof depends on

None.

## Sources

- Y. Cai, A. Oikonomou, W. Zheng, "Finite-Time Last-Iterate Convergence for Learning in Multi-Player Games", NeurIPS 2022; full version "Tight Last-Iterate Convergence of the Extragradient and the Optimistic Gradient Descent-Ascent Algorithm for Constrained Monotone Variational Inequalities", arXiv:2204.09228. The result is stated in the Preliminaries section, paragraph "Equilibria of Monotone Games".
