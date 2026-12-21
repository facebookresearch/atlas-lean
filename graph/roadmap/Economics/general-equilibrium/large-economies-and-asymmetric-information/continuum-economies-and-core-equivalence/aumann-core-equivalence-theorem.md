# Aumann's core equivalence theorem

Let $\mathcal{E}$ be an [atomless continuum exchange economy](atomless-continuum-exchange-economy.md) with $\ell$ commodities whose space of traders is $T = [0, 1]$ with Lebesgue measure, and suppose that:

- *aggregate positivity*: $\int_T e \, d\mu \gg 0$;
- *desirability*: for every $t \in T$ and all $w, z \in \Omega$ with $w \ge z$ and $w \ne z$, $w \succ_t z$;
- *continuity*: for every $t \in T$ and $z \in \Omega$ the sets $\{w \in \Omega : w \succ_t z\}$ and $\{w \in \Omega : z \succ_t w\}$ are open in $\Omega$.

Then

$$
\operatorname{Core}(\mathcal{E}) = \{x : x \text{ is a competitive allocation of } \mathcal{E}\}.
$$

The relations $\succ_t$ need not be complete, transitive or convex, and individual endowments may vanish.

## Remarks

In a market where every trader is negligible, the allocations that no coalition can improve upon are exactly the competitive allocations. This is the exact continuum counterpart of the [Debreu–Scarf replica theorem](../../../../GameTheory/cooperative-games/exchange-economies/debreu-scarf-replica-theorem.md), where the core shrinks toward the competitive allocations only in the limit of replication.

## Expansion

1. *Competitive allocations lie in the core.* Let $(p, x)$ be a competitive equilibrium and suppose a coalition $S$ blocks $x$ through $y$. For almost every $t \in S$, $y(t) \succ_t x(t)$ and the maximality of $x(t)$ on $B_t(p)$ force $p \cdot y(t) > p \cdot e(t)$. Integrating over $S$ gives $p \cdot \int_S y \, d\mu > p \cdot \int_S e \, d\mu$, contradicting $\int_S y \, d\mu = \int_S e \, d\mu$.
2. *Aggregate improvement set.* Fix $x$ in the core and put $F(t) = \{z \in \mathbb{R}^\ell : z + e(t) \in \Omega,\ z + e(t) \succ_t x(t)\}$ and $G(t) = F(t) \cup \{0\}$. Let $\int G$ be the set of integrals $\int_T g \, d\mu$ of integrable selections $g$ of $G$. Lyapunov's convexity theorem for atomless vector measures shows that $\int G$ is convex.
3. *No strictly negative aggregate improvement.* Suppose some integrable selection $g$ of $G$ has $\int_T g \, d\mu \ll 0$. Then $S = \{t : g(t) \in F(t)\}$ has positive measure. Using continuity, Aumann replaces $g$ on $S$ by values at rational points of $F(t)$; using desirability, he compares the bundles obtained by distributing the surplus $-\int_T g \, d\mu$ over $S$ directly with $x(t)$. This yields an allocation for a coalition of positive measure that the coalition can afford and that each of its members prefers to $x(t)$, so $x$ is blocked, a contradiction. Hence $\int G$ is disjoint from the open negative orthant.
4. *Separation.* Separating the convex set $\int G$ from the open convex negative orthant yields $p \ne 0$ with $p \cdot z \ge 0$ for all $z \in \int G$ and $p \cdot z \le 0$ for every $z \ll 0$, so $p \ge 0$.
5. *From the aggregate to individuals.* A measurable-selection argument turns this into: for almost every $t$, every $z \in F(t)$ satisfies $p \cdot z \ge 0$. By desirability, $x(t) + \varepsilon \mathbf{1} - e(t) \in F(t)$ for every $\varepsilon > 0$, where $\mathbf{1} = (1, \dots, 1)$, so $p \cdot x(t) \ge p \cdot e(t)$ almost everywhere, and $\int_T x \, d\mu = \int_T e \, d\mu$ forces equality almost everywhere.
6. *Equilibrium.* Aumann first shows $p \gg 0$ from aggregate positivity, desirability and continuity. A trader with $p \cdot e(t) > 0$ then has a cheaper point, and continuity upgrades the inequality of step 5 to the maximality of $x(t)$ on $B_t(p)$; traders with vanishing endowment are treated separately.

## Depends on

- [Atomless continuum exchange economy](atomless-continuum-exchange-economy.md)

## Proof depends on

- [Lyapunov convexity theorem](../../../../MeasureTheory/measures/lyapunov-convexity-theorem/lyapunov-convexity.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- Robert J. Aumann, *Markets with a Continuum of Traders*, *Econometrica* 32(1/2):39–50, 1964, [doi:10.2307/1913732](https://doi.org/10.2307/1913732): the Theorem of Section 2 (*The core coincides with the set of equilibrium allocations*), under assumptions (2.1) (aggregate positivity), (2.2) (desirability), (2.3) (continuity) and (2.4) (measurability, part of the linked definition); Aumann assumes neither completeness nor transitivity of the preferences. Proof in Section 4.
