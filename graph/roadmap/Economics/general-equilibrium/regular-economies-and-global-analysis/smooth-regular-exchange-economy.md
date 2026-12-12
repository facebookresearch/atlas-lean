# Smooth Regular Exchange Economy

A smooth exchange economy is an [exchange economy](../first-welfare-theorem/exchange-economy.md) described by continuously differentiable demand functions and parametrized by the profile of initial endowments. Regularity asks that the Jacobian of aggregate excess demand be nonsingular at every equilibrium.

## Definition

Fix $\ell \ge 2$ commodities and $m \ge 1$ consumers. Let

$$
S = \Bigl\{p \in \mathbb{R}^\ell_{++} : \sum_{h=1}^\ell p^h = 1\Bigr\}
$$

be the open price simplex. A *smooth demand function* is a $C^1$ map $f \colon S \times (0, \infty) \to \mathbb{R}^\ell_+$ such that:

- *Walras's law*: $p \cdot f(p, w) = w$ for all $(p, w)$;
- *boundary condition*: if $p_n \in S$ converges to a point of the relative boundary of the closed simplex and $w_n \to w > 0$, then $\lVert f(p_n, w_n) \rVert \to \infty$.

Each $f$ is extended to $\mathbb{R}^\ell_{++} \times (0, \infty)$ by homogeneity of degree zero: $f(p, w) = f\bigl(p / \textstyle\sum_h p^h,\ w / \sum_h p^h\bigr)$.

A *smooth exchange economy* is given by smooth demand functions $f_1, \dots, f_m$ and an endowment profile $\omega = (\omega_1, \dots, \omega_m)$ in the space of economies $\Omega = (\mathbb{R}^\ell_{++})^m$, an open subset of $\mathbb{R}^{\ell m}$. Its *aggregate excess demand* is

$$
Z_\omega(p) = \sum_{i=1}^m \bigl(f_i(p, p \cdot \omega_i) - \omega_i\bigr), \qquad p \in \mathbb{R}^\ell_{++},
$$

which is $C^1$, homogeneous of degree zero, and satisfies Walras's law $p \cdot Z_\omega(p) = 0$.

- An *equilibrium price* of $\omega$ is a $p \in S$ with $Z_\omega(p) = 0$; write $E(\omega)$ for the set of equilibrium prices. By Walras's law, $Z^\ell_\omega(p) = 0$ follows from $Z^h_\omega(p) = 0$ for $h < \ell$.
- The *Jacobian* at $p \in \mathbb{R}^\ell_{++}$ is the $(\ell - 1) \times (\ell - 1)$ matrix

    $$
    J_\omega(p) = \Bigl(\frac{\partial Z^h_\omega}{\partial p^k}(p)\Bigr)_{1 \le h, k \le \ell - 1},
    $$

    the derivative of the first $\ell - 1$ excess demands with respect to the first $\ell - 1$ prices, taking commodity $\ell$ as numeraire.
- The economy $\omega$ is *regular* if $J_\omega(p)$ is nonsingular for every $p \in E(\omega)$, and *critical* otherwise.
- The *index* of a regular equilibrium $p \in E(\omega)$ is $\operatorname{index}_\omega(p) = \operatorname{sign} \det\bigl(-J_\omega(p)\bigr) \in \{-1, +1\}$.
- The *equilibrium set* is $\mathcal{E} = \{(p, \omega) \in S \times \Omega : Z_\omega(p) = 0\}$, with natural projection $\pi(p, \omega) = \omega$.

## Depends on

- [Exchange Economy](../first-welfare-theorem/exchange-economy.md)
- [Walras's Law for Excess Demand](../dot-product-excess-demand-eq-zero.md)

## Sources

- Gerard Debreu, "Economies with a Finite Set of Equilibria", *Econometrica* 38(3):387–392, 1970, [doi:10.2307/1909545](https://doi.org/10.2307/1909545).
- Egbert Dierker, "Two Remarks on the Number of Equilibria of an Economy", *Econometrica* 40(5):951–953, 1972, [doi:10.2307/1912091](https://doi.org/10.2307/1912091).
