# Bewley's equilibrium existence theorem in $L^\infty$

Let $(M, \mathcal{M}, \nu)$ be a finite measure space with $\nu(M) > 0$, and let $L^\infty = L^\infty(M, \mathcal{M}, \nu)$ be paired with $L^1 = L^1(M, \mathcal{M}, \nu)$ by

$$
\langle p, x \rangle = \int_M p \, x \, d\nu .
$$

The *Mackey topology* $\tau(L^\infty, L^1)$ is the finest locally convex topology on $L^\infty$ whose continuous dual is $L^1$. Write $L^\infty_+$ for the cone of almost everywhere nonnegative elements and $\mathbf{1}$ for the constant function $1$.

Consider an exchange economy with consumers $i = 1, \dots, m$, where $m \ge 1$, consumption set $L^\infty_+$, endowments $\omega_i \in L^\infty_+$, and complete and transitive preferences $\succsim_i$ on $L^\infty_+$ with strict parts $\succ_i$ such that, for every $i$:

- (B1) *convexity*: each upper contour set $\{y \in L^\infty_+ : y \succsim_i x\}$ is convex;
- (B2) *Mackey continuity*: for every $x \in L^\infty_+$ the sets $\{y : y \succsim_i x\}$ and $\{y : x \succsim_i y\}$ are closed in $L^\infty_+$ for $\tau(L^\infty, L^1)$;
- (B3) *strict monotonicity*: $x + z \succ_i x$ whenever $x, z \in L^\infty_+$ and $z \ne 0$;
- (B4) *interior endowments*: there is $\varepsilon > 0$ with $\omega_i \ge \varepsilon \mathbf{1}$ almost everywhere.

Then there exist a price density $p \in L^1$ with $p \ge 0$ and $p \ne 0$, and an allocation $(x_1, \dots, x_m) \in (L^\infty_+)^m$ with $\sum_i x_i = \sum_i \omega_i$, such that each $x_i$ is $\succsim_i$-maximal on the budget set

$$
\{y \in L^\infty_+ : \langle p, y \rangle \le \langle p, \omega_i \rangle\}.
$$

## Remarks

The equilibrium price is countably additive: it lies in $L^1$ rather than merely in the dual of $L^\infty$, which also contains purely finitely additive functionals. Commodity spaces of this kind model consumption indexed by time or by states of the world.

## Expansion

1. *Finite-dimensional approximations.* Restrict the economy to finite-dimensional subspaces of $L^\infty$ spanned by indicator functions of finite measurable partitions of $M$, together with $\mathbf{1}$ and the endowments. Each restricted economy has convex, continuous and monotone preferences and interior endowments, and a finite-dimensional existence argument based on the Kakutani fixed-point theorem gives it an equilibrium with a normalized price.
2. *Limit price.* View the normalized prices as elements of the dual of $L^\infty$ of norm one on the positive cone, and take a weak-star cluster point along the directed set of subspaces, which exists by the Banach–Alaoglu–Bourbaki theorem. The limit allocation is feasible, and separation arguments of Hahn–Banach type show that the limit functional supports a quasi-equilibrium.
3. *Countable additivity.* Decompose the limit functional into a countably additive part, an element of $L^1$, and a purely finitely additive part, by the Yosida–Hewitt decomposition of a bounded finitely additive measure. No page states that decomposition yet; a good expansion adds it as a planned page. Mackey continuity of preferences implies that the countably additive part alone supports the equilibrium allocation and is nonzero.
4. *Equilibrium.* Interior endowments give every consumer a cheaper point, which upgrades the quasi-equilibrium to a competitive equilibrium.

## Proof depends on

- [Kakutani fixed-point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- Truman F. Bewley, "Existence of equilibria in economies with infinitely many commodities", *Journal of Economic Theory* 4(3):514–540, 1972, [doi:10.1016/0022-0531(72)90136-6](https://doi.org/10.1016/0022-0531(72)90136-6).
