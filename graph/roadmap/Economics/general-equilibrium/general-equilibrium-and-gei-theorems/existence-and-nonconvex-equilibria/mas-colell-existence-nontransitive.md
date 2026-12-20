# Mas-Colell existence without complete or transitive preferences

Mas-Colell proved that a pure exchange economy has a Walrasian equilibrium when strict preferences are only irreflexive, convex and continuous, so neither completeness nor transitivity of tastes is needed for existence.

**Setting.** A pure exchange economy with $\ell\ge 2$ commodities and consumers $i=1,\dots,m$, each with consumption set $\mathbb{R}^{\ell}_{+}$ and endowment $\omega_i\in\mathbb{R}^{\ell}_{++}$. Tastes are strict-preference correspondences $P_i:\mathbb{R}^{\ell}_{+}\rightrightarrows\mathbb{R}^{\ell}_{+}$. Prices lie in $\Delta=\{p\in\mathbb{R}^{\ell}_{+}:\sum_h p_h=1\}$ and the budget set is $B_i(p)=\{x\in\mathbb{R}^{\ell}_{+}:p\cdot x\le p\cdot\omega_i\}$.

**Theorem (Mas-Colell 1974).** Suppose for every $i$: the graph of $P_i$ is open in $\mathbb{R}^{\ell}_{+}\times\mathbb{R}^{\ell}_{+}$; $x\notin\operatorname{co}P_i(x)$ for all $x$; and $P_i$ is strongly monotone, meaning $y\ge x$ and $y\neq x$ imply $y\in P_i(x)$. Then there are $p^*\in\Delta$ and $x^*=(x_1^*,\dots,x_m^*)$ such that for every $i$

$$
x_i^*\in B_i(p^*),\qquad P_i(x_i^*)\cap B_i(p^*)=\varnothing,
$$

and $\sum_i x_i^*=\sum_i\omega_i$. Moreover $p^*\gg 0$.

## Depends on

None.

## Proof depends on

[Shafer-Sonnenschein equilibrium of abstract economies](shafer-sonnenschein-abstract-economy.md)

## Expansion

- Truncate consumption to a compact cube containing the aggregate endowment in its interior.
- Form an abstract economy with the $m$ consumers (constraint $B_i(p)$, preference $P_i$) and a price player choosing $p\in\Delta$ to maximize $p\cdot\sum_i(x_i-\omega_i)$; interior endowments make each $B_i$ continuous.
- Apply the abstract-economy existence theorem and use strong monotonicity to show the price player's choice clears markets with $p^*\gg 0$, so truncation does not bind.

## Sources

- [Mas-Colell (1974), An equilibrium existence theorem without complete or transitive preferences, Journal of Mathematical Economics 1, 237-246](https://doi.org/10.1016/0304-4068(74)90015-9)
