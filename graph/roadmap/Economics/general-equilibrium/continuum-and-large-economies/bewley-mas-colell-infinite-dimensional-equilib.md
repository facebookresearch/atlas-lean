# Bewley–Mas-Colell Equilibrium Existence in Infinite-Dimensional Commodity Spaces

With infinitely many commodities, such as consumption indexed by time or by states of the world, a competitive equilibrium exists with a price system given by an integrable density, provided preferences are continuous in the Mackey topology. Mas-Colell later proved existence of a quasi-equilibrium in commodity spaces that are topological vector lattices, where the positive cone may have no interior points.

## Statement

**Theorem 1 (Bewley).** Let $(M, \mathcal{M}, \nu)$ be a nonzero finite measure space ($\nu(M) > 0$) and let $L^\infty = L^\infty(M, \mathcal{M}, \nu)$ be paired with $L^1 = L^1(M, \mathcal{M}, \nu)$ by

$$
\langle p, x \rangle = \int_M p \, x \, d\nu .
$$

The *Mackey topology* $\tau(L^\infty, L^1)$ is the finest locally convex topology on $L^\infty$ whose continuous dual is $L^1$. Write $L^\infty_+$ for the cone of almost everywhere nonnegative elements and $\mathbf{1}$ for the constant function $1$.

Consider an exchange economy with consumers $i = 1, \dots, m$, consumption set $L^\infty_+$, endowments $\omega_i \in L^\infty_+$, and complete and transitive preferences $\succsim_i$ on $L^\infty_+$ such that, for every $i$:

- (B1) *convexity*: each upper contour set $\{y \in L^\infty_+ : y \succsim_i x\}$ is convex;
- (B2) *Mackey continuity*: for every $x \in L^\infty_+$ the sets $\{y : y \succsim_i x\}$ and $\{y : x \succsim_i y\}$ are closed in $L^\infty_+$ for $\tau(L^\infty, L^1)$;
- (B3) *strict monotonicity*: $x + z \succ_i x$ whenever $x, z \in L^\infty_+$ and $z \ne 0$;
- (B4) *interior endowments*: there is $\varepsilon > 0$ with $\omega_i \ge \varepsilon \mathbf{1}$ almost everywhere.

Then there exist a price density $p \in L^1$ with $p \ge 0$ and $p \ne 0$, and an allocation $(x_1, \dots, x_m) \in (L^\infty_+)^m$ with $\sum_i x_i = \sum_i \omega_i$, such that each $x_i$ is $\succsim_i$-maximal on the budget set

$$
\{y \in L^\infty_+ : \langle p, y \rangle \le \langle p, \omega_i \rangle\}.
$$

The point is that the equilibrium price is countably additive: it lies in $L^1$ rather than merely in the dual of $L^\infty$, which also contains purely finitely additive functionals.

**Theorem 2 (Mas-Colell).** Let $L$ be a Hausdorff locally convex topological vector lattice: a vector lattice with a Hausdorff locally convex topology $\tau$ that has a base of solid neighborhoods of $0$. Write $L'$ for its continuous dual, $L_+$ for its positive cone, $x > 0$ when $x \in L_+$ and $x \ne 0$, and $[0, \omega] = \{x \in L : 0 \le x \le \omega\}$ for the order interval. Consider an exchange economy with consumers $i = 1, \dots, m$, consumption set $L_+$, endowments $\omega_i \in L_+$ and complete and transitive preferences $\succsim_i$ on $L_+$ such that, for every $i$:

- (M1) *convexity and monotonicity*: each upper contour set $\{y \in L_+ : y \succsim_i x\}$ is convex, and $x + z \succsim_i x$ whenever $x, z \in L_+$;
- (M2) *continuity*: each upper contour set $\{y \in L_+ : y \succsim_i x\}$ is closed for the weak topology $\sigma(L, L')$, and each lower contour set $\{y \in L_+ : x \succsim_i y\}$ is closed for $\tau$;
- (M3) *uniform properness*: there are $v \in L_+$ and a $\tau$-neighborhood $V$ of $0$, the same for all consumers, such that for every $x \in L_+$ and every $\alpha > 0$ no bundle $y \in L_+$ of the form $y = x - \alpha v + z$ with $z \in \alpha V$ satisfies $y \succsim_i x$;
- (M4) *positive aggregate endowment*: $\omega = \sum_i \omega_i > 0$;
- (M5) *weak compactness*: the order interval $[0, \omega]$ is compact for $\sigma(L, L')$.

Then there exist a price functional $p \in L'$ with $p \ne 0$ and $p(x) \ge 0$ for every $x \in L_+$, and an allocation $(x_1, \dots, x_m) \in (L_+)^m$ with $\sum_i x_i = \omega$, that form a *quasi-equilibrium*: for every $i$,

$$
p(x_i) = p(\omega_i) \quad \text{and} \quad p(y) \ge p(\omega_i) \text{ for every } y \in L_+ \text{ with } y \succsim_i x_i .
$$

The conclusion is a quasi-equilibrium rather than a competitive equilibrium: each consumer minimizes expenditure on the upper contour set of $x_i$, which yields preference maximization on the budget set only for consumers who have a cheaper point. Uniform properness replaces the interiority hypothesis (B4) of Theorem 1, which cannot hold in lattices such as $L^p$ with $1 \le p < \infty$, whose positive cone has empty interior.

## Depends on

- [Exchange Economy](../first-welfare-theorem/exchange-economy.md)

## Proof depends on

- [Existence of Walrasian Equilibrium](../existence-of-competitive-equilibrium/exists-is-walrasian-equilibrium-of-is-ma.md)
- [Hahn–Banach Theorem (Real, Sublinear Form)](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Expansion

1. *Finite-dimensional approximations.* Restrict the economy to finite-dimensional subspaces of $L^\infty$ spanned by indicator functions of finite measurable partitions of $M$, together with $\mathbf{1}$ and the endowments. Each restricted economy satisfies the hypotheses of the finite existence theorem and has an equilibrium with a normalized price.
2. *Limit price.* View the normalized prices as elements of the dual of $L^\infty$, of norm one on the positive cone, and take a weak-star cluster point along the directed set of subspaces. The limit allocation is feasible, and the limit functional supports a quasi-equilibrium; separation arguments of Hahn–Banach type identify the supporting functional.
3. *Countable additivity.* Decompose the limit functional into a countably additive part (an element of $L^1$) and a purely finitely additive part (Yosida–Hewitt decomposition). Mackey continuity of preferences implies that the countably additive part alone supports the equilibrium allocation and is nonzero.
4. *Equilibrium.* Interior endowments provide a cheaper point for every consumer, which upgrades the quasi-equilibrium to a competitive equilibrium.
5. *Theorem 2.* Mas-Colell follows Negishi's welfare-weight approach. Weak compactness of $[0, \omega]$ and weak closedness of upper contour sets give maximizers of weighted social welfare. Uniform properness and the Riesz–Kantorovich lattice structure of $L'$ supply a supporting price (a second welfare theorem without interior points of $L_+$). A fixed-point argument over the welfare weights, using the $\tau$-continuity of preferences, balances every consumer's budget to yield a quasi-equilibrium.

## Sources

- Truman F. Bewley, "Existence of equilibria in economies with infinitely many commodities", *Journal of Economic Theory* 4(3):514–540, 1972, [doi:10.1016/0022-0531(72)90136-6](https://doi.org/10.1016/0022-0531(72)90136-6).
- Andreu Mas-Colell, "The Price Equilibrium Existence Problem in Topological Vector Lattices", *Econometrica* 54(5):1039–1053, 1986, [doi:10.2307/1912321](https://doi.org/10.2307/1912321).
