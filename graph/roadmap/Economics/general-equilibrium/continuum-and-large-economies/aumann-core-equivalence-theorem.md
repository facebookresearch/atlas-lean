# Aumann's Core Equivalence Theorem

In a market where every trader is negligible, the allocations that no coalition can improve upon are exactly the competitive allocations. This is the exact continuum counterpart of the [Debreu–Scarf replica theorem](../../../GameTheory/cooperative-games/exchange-economies/debreu-scarf-replica-theorem.md), where the core shrinks toward the competitive allocations only in the limit of replication.

## Statement

Let $\mathcal{E}$ be an [atomless continuum exchange economy](atomless-continuum-exchange-economy.md) satisfying hypotheses (A0)–(A3) of that page: ordered, continuous and strictly monotone preferences and a strictly positive aggregate endowment. Then

$$
\operatorname{Core}(\mathcal{E}) = \{x : x \text{ is a competitive allocation of } \mathcal{E}\}.
$$

Moreover, every price vector $p$ for which $(p, x)$ is a competitive equilibrium satisfies $p \gg 0$.

No convexity of preferences is required, and individual endowments may vanish; only the aggregate endowment is assumed strictly positive.

## Depends on

- [Atomless Continuum Exchange Economy](atomless-continuum-exchange-economy.md)
- [Exchange Economy](../first-welfare-theorem/exchange-economy.md)

## Proof depends on

- [Atomless Continuum Exchange Economy](atomless-continuum-exchange-economy.md)
- [Hahn–Banach Theorem (Real, Sublinear Form)](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Expansion

1. *Competitive allocations lie in the core.* Let $(p, x)$ be a competitive equilibrium and suppose a coalition $S$ blocks $x$ through $y$. For almost every $t \in S$, $y(t) \succ_t x(t)$ and preference maximization on $B_t(p)$ force $p \cdot y(t) > p \cdot e(t)$. Integrating over $S$ gives $p \cdot \int_S y \, d\mu > p \cdot \int_S e \, d\mu$, contradicting $\int_S y \, d\mu = \int_S e \, d\mu$.
2. *Aggregate improvement set.* Fix $x$ in the core and put $F(t) = \{z \in \mathbb{R}^\ell : z + e(t) \in \Omega,\ z + e(t) \succ_t x(t)\}$ and $G(t) = F(t) \cup \{0\}$. Let $\int G$ be the set of integrals $\int_T g \, d\mu$ of integrable selections $g$ of $G$. Lyapunov's convexity theorem for atomless vector measures shows that $\int G$ is convex.
3. *No strictly negative aggregate improvement.* If $\int_T g \, d\mu = z \ll 0$, let $S = \{t : g(t) \in F(t)\}$; then $\mu(S) > 0$ and $y(t) = g(t) + e(t) - z / \mu(S)$ satisfies $\int_S y \, d\mu = \int_S e \, d\mu$, while strict monotonicity and transitivity give $y(t) \succ_t x(t)$ on $S$. So $S$ blocks $x$, a contradiction. Hence $\int G$ is disjoint from the open negative orthant.
4. *Separation.* A separating hyperplane (the finite-dimensional case of the Hahn–Banach theorem) yields $p \ne 0$ with $p \cdot z \ge 0$ for all $z \in \int G$ and $p \cdot z \le 0$ for every $z \ll 0$; separation from the open negative orthant gives $p \ge 0$.
5. *From the aggregate to individuals.* A measurable-selection argument turns this into: for almost every $t$, every $z \in F(t)$ satisfies $p \cdot z \ge 0$. By continuity, $p \cdot x(t) \ge p \cdot e(t)$ almost everywhere, and $\int_T x \, d\mu = \int_T e \, d\mu$ forces equality almost everywhere, so $(p, x)$ is a quasi-equilibrium.
6. *From quasi-equilibrium to equilibrium.* Since $\int_T e \, d\mu \gg 0$ and $p \ge 0$, $p \ne 0$, the traders with $p \cdot e(t) > 0$ form a coalition; each has a cheaper point, and continuity upgrades cost minimization to preference maximization on $B_t(p)$. Strict monotonicity then forces $p \gg 0$, and traders with $p \cdot e(t) = 0$ have $B_t(p) = \{0\}$, where maximization is trivial.

## Sources

- Robert J. Aumann, "Markets with a Continuum of Traders", *Econometrica* 32(1/2):39–50, 1964, [doi:10.2307/1913732](https://doi.org/10.2307/1913732).
