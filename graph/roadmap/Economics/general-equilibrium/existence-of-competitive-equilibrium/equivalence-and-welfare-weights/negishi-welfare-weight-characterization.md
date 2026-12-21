# Negishi's welfare-weight characterization of Walrasian equilibrium

Consider an exchange economy with $m \ge 1$ consumers and $\ell \ge 1$ commodities, utility functions $u_i \colon \mathbb{R}^\ell_+ \to \mathbb{R}$ that are continuous, concave and strictly increasing ($z \ge z'$ and $z \ne z'$ imply $u_i(z) > u_i(z')$), and endowments $\omega_i \in \mathbb{R}^\ell_+$ with aggregate endowment $\omega = \sum_i \omega_i \gg 0$. Prices are nonnegative and not all zero ($p \in \mathbb{R}^\ell_+ \setminus \{0\}$). For welfare weights $\alpha$ in the simplex $\Delta = \{\alpha \in \mathbb{R}^m_+ : \sum_i \alpha_i = 1\}$ consider the welfare problem

$$
W(\alpha) = \max\Bigl\{\sum_{i=1}^m \alpha_i u_i(x_i) : x_i \in \mathbb{R}^\ell_+,\ \sum_{i=1}^m x_i \le \omega\Bigr\}.
$$

1. *Equilibria maximize weighted welfare.* If $(p, x)$ is a Walrasian equilibrium, then there is $\alpha \in \Delta$ such that $x$ solves the welfare problem for $\alpha$.
2. *Balanced welfare maxima are equilibria.* Let $\alpha \in \Delta$ with $\alpha \gg 0$ and let $x$ solve the welfare problem for $\alpha$. Then $\sum_i x_i = \omega$, and there is a multiplier $p \in \mathbb{R}^\ell_+ \setminus \{0\}$ for the resource constraint such that each $x_i$ maximizes $\alpha_i u_i(z) - p \cdot z$ over $z \in \mathbb{R}^\ell_+$. If moreover $p \cdot x_i = p \cdot \omega_i$ for every $i$, then $(p, x)$ is a Walrasian equilibrium.
3. *Existence through weights.* If $\omega_i \gg 0$ for every $i$, there are weights $\alpha \gg 0$, a solution $x$ and a multiplier $p$ as in part 2 with $p \cdot x_i = p \cdot \omega_i$ for every $i$; hence a Walrasian equilibrium exists.

## Remarks

Searching over welfare weights instead of prices gives an alternative route to the existence of equilibrium.

## Expansion

1. *Part 1.* A Walrasian equilibrium allocation is Pareto efficient by the first welfare theorem. Concavity makes the utility possibility set $\{v \in \mathbb{R}^m : v_i \le u_i(x'_i) \text{ for a feasible } x'\}$ convex, and $\bigl(u_i(x_i)\bigr)_i$ lies on its boundary. Separating it from the open convex set of utility vectors that strictly dominate $\bigl(u_i(x_i)\bigr)_i$ gives $\alpha \ne 0$, which is nonnegative because the set is closed under decreasing coordinates; normalize it into $\Delta$.
2. *Multiplier.* The welfare problem minimizes the convex function $-\sum_i \alpha_i u_i(x_i)$ over the convex set $(\mathbb{R}^\ell_+)^m$ subject to the $\ell$ affine constraints $\sum_i x_i - \omega \le 0$, and $x_i = \omega / (2m)$ is strictly feasible. Slater's theorem gives a multiplier $p \ge 0$, and the Lagrangian separates across consumers.
3. *Nondegeneracy.* If $p = 0$, the term $\alpha_i u_i(z)$ would have no maximizer on $\mathbb{R}^\ell_+$, since $u_i$ is strictly increasing; and any slack in $\sum_i x_i \le \omega$ could be given to a consumer with $\alpha_i > 0$, raising welfare. Hence $p \ne 0$ and $\sum_i x_i = \omega$.
4. *Budget balance gives equilibrium.* If $p \cdot z \le p \cdot \omega_i = p \cdot x_i$, then $\alpha_i u_i(z) \le \alpha_i u_i(x_i) + p \cdot z - p \cdot x_i \le \alpha_i u_i(x_i)$, so $x_i$ maximizes $u_i$ on the budget set.
5. *Part 3.* Consider the correspondence on $\Delta$ sending $\alpha$ to the weights adjusted by the budget surpluses $p \cdot \omega_i - p \cdot x_i$ of the welfare solutions. Interior endowments keep the fixed points away from the boundary of $\Delta$, and the Kakutani fixed-point theorem yields weights at which every budget balances.

## Depends on

- [Pure exchange economy](../../first-welfare-theorem/exchange-economy.md)
- [Walrasian equilibrium of an exchange economy](../../first-welfare-theorem/is-walrasian-equilibrium.md)

## Proof depends on

- [Walrasian equilibrium allocations are Pareto efficient](../../first-welfare-theorem/is-pareto-efficient-of-is-walrasian-equi.md)
- [Slater's theorem, multiplier form](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/exists-multiplier-of-slater.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)
- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Sources

- Takashi Negishi, "Welfare Economics and Existence of an Equilibrium for a Competitive Economy", *Metroeconomica* 12(2–3):92–97, 1960, [doi:10.1111/j.1467-999x.1960.tb00275.x](https://doi.org/10.1111/j.1467-999x.1960.tb00275.x).
