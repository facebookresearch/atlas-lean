# Mas-Colell's quasi-equilibrium existence theorem in topological vector lattices

Let $L$ be a Hausdorff locally convex topological vector lattice: a vector lattice with a Hausdorff locally convex topology $\tau$ that has a base of solid neighborhoods of $0$. Write $L'$ for its continuous dual, $L_+$ for its positive cone, $x > 0$ when $x \in L_+$ and $x \ne 0$, and $[0, \omega] = \{x \in L : 0 \le x \le \omega\}$ for an order interval. Consider an exchange economy with consumers $i = 1, \dots, m$, where $m \ge 1$, consumption set $L_+$, endowments $\omega_i \in L_+$ and complete and transitive preferences $\succsim_i$ on $L_+$ such that, for every $i$:

- (M1) *convexity and monotonicity*: each upper contour set $\{y \in L_+ : y \succsim_i x\}$ is convex, and $x + z \succsim_i x$ whenever $x, z \in L_+$;
- (M2) *continuity*: each upper contour set $\{y \in L_+ : y \succsim_i x\}$ is closed for the weak topology $\sigma(L, L')$, and each lower contour set $\{y \in L_+ : x \succsim_i y\}$ is closed for $\tau$;
- (M3) *uniform properness*: there are $v \in L_+$ and a $\tau$-neighborhood $V$ of $0$, the same for all consumers, such that for every $x \in L_+$ and every $\alpha > 0$ no bundle $y \in L_+$ of the form $y = x - \alpha v + z$ with $z \in \alpha V$ satisfies $y \succsim_i x$;
- (M4) *positive aggregate endowment*: $\omega = \sum_i \omega_i > 0$;
- (M5) *weak compactness*: the order interval $[0, \omega]$ is compact for $\sigma(L, L')$.

Then there exist a price functional $p \in L'$ with $p \ne 0$ and $p(x) \ge 0$ for every $x \in L_+$, and an allocation $(x_1, \dots, x_m) \in (L_+)^m$ with $\sum_i x_i = \omega$, that form a *quasi-equilibrium*: for every $i$,

$$
p(x_i) = p(\omega_i) \quad \text{and} \quad p(y) \ge p(\omega_i) \text{ for every } y \in L_+ \text{ with } y \succsim_i x_i .
$$

## Remarks

The conclusion is a quasi-equilibrium rather than a competitive equilibrium: each consumer minimizes expenditure on the upper contour set of $x_i$, which yields preference maximization on the budget set only for consumers who have a cheaper point. Uniform properness takes the place of the interior-endowment hypothesis of [Bewley's equilibrium existence theorem in $L^\infty$](bewley-equilibrium-in-l-infinity.md), which cannot hold in infinite-dimensional lattices such as $L^p(\mu)$ with $1 \le p < \infty$ over an atomless measure $\mu$, whose positive cone has empty interior.

## Expansion

One route is the welfare-weight method of [Negishi's welfare-weight characterization of competitive equilibrium](../existence-of-competitive-equilibrium/equivalence-and-welfare-weights/negishi-welfare-weight-characterization.md):

1. *Weighted welfare maxima.* Weak compactness of $[0, \omega]$ and weak closedness of upper contour sets give, for every vector of welfare weights, a feasible allocation that is maximal for the weighted social ordering.
2. *Supporting prices.* Uniform properness and the lattice structure of $L'$ supply a price that supports such a maximal allocation, a second welfare theorem without interior points of $L_+$; it rests on a separation argument of Hahn–Banach type.
3. *Balancing budgets.* A fixed-point argument over the welfare weights, using the $\tau$-closedness of lower contour sets, balances every consumer's budget and yields a quasi-equilibrium.

## Proof depends on

- [Kakutani fixed-point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- Andreu Mas-Colell, "The Price Equilibrium Existence Problem in Topological Vector Lattices", *Econometrica* 54(5):1039–1054, 1986, [JSTOR 1912321](https://www.jstor.org/stable/1912321).
- Charalambos D. Aliprantis, Rabee Tourky and Nicholas C. Yannelis, "Cone Conditions in General Equilibrium Theory", *Journal of Economic Theory* 92(1):96–121, 2000, [doi:10.1006/jeth.1999.2622](https://doi.org/10.1006/jeth.1999.2622), Definition 2.1(1): Mas-Colell's uniform properness in cone form.
