# Fixed points and equilibrium (weeks 13–14)

Part of [Mathematical methods for economics and computation](README.md).

Optimization certificates (weeks 7–12) prove that a proposed answer is best. Equilibrium existence is a different kind of claim: a point exists at which no one wants to move, but the proof does not say how to find it. These two weeks follow that claim from Brouwer's theorem to Nash equilibrium and competitive prices.

## Week 13: Brouwer's theorem

### Objectives

- State Brouwer's fixed-point theorem on the standard simplex, on a nonempty compact convex set, and on the closed Euclidean unit ball, including dimension zero.
- For each hypothesis (continuity, compactness, convexity, mapping into the set), give a map that satisfies the others and has no fixed point.
- Compute fixed points of simple maps by hand and confirm that the theorem's conclusion matches.

### Prerequisites

- Use `MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights` ([source](../../../MathlibExt/Analysis/Convex/StdSimplexHull.lean)) for convexity of the current simplex's weight vectors. The older set-valued `isCompact_stdSimplex` and `convex_stdSimplex` are deprecated; week 5 lists them for orientation only.
- `MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint_stdSimplex` ([source](../../../MathlibExt/Analysis/Convex/BrouwerFixedPoint.lean), [page](../../../blueprint/roadmap/Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point.md)): every continuous self-map of `Convexity.StdSimplex ℝ (Fin (n + 1))` has a fixed point.
- `MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint` (same file): if $K$ is a nonempty compact convex subset of a finite-dimensional real normed space and $f$ is continuous on $K$ with $f(K) \subseteq K$, then $f(x) = x$ for some $x \in K$. Both theorems are proved from the Knaster–Kuratowski–Mazurkiewicz lemma, `MathlibExt.Analysis.Convex.KKM.kkm_lemma` ([page](../../../blueprint/roadmap/Geometry/convex-geometry/combinatorial-convexity/kkm-lemma.md)), discharged by `kkmProperty`; the variants ending in `_of_kkm` take that lemma as a hypothesis and are not the ones to cite.
- `MathlibExt.Topology.FixedPoint.BrouwerWanted.brouwer_fixedPoint_closedBall` ([source](../../../MathlibExt/Topology/FixedPoint/Brouwer.lean), [page](../../../blueprint/roadmap/Topology/not-yet-classified/brouwer/brouwer-fixed-point-closed-ball.md)): for every $n$, every continuous map from the closed unit ball of `EuclideanSpace ℝ (Fin n)` to itself, as a map of the subtype, has a fixed point. (The namespace name is historical; the theorem is proved there, by a homological no-retraction argument.)

### Lesson

Papadimitriou (*Algorithmic Game Theory*, ch. 2, §2.2.1, p. 32) states the form used in computer science: every continuous function from the $n$-dimensional unit ball to itself has a fixed point, and Nash's existence proof reduces mixed equilibrium to such a fixed point. Atlas has this statement exactly, `brouwer_fixedPoint_closedBall`, for the closed unit ball of $\mathbb{R}^n$ with the Euclidean norm, phrased for maps of the subtype `closedBall 0 1`. Dimension zero is included: $\mathbb{R}^0$ is a single point, its unit ball is that point, and the only self-map fixes it.

The compact convex form, `exists_fixedPoint`, is the one economists use, because strategy sets and price sets are simplices or products of simplices rather than balls. The unit ball is itself nonempty (it contains $0$), compact (closed and bounded in finite dimension) and convex (the norm is convex), so the compact convex form also covers it once a subtype map is extended to the ambient space.

*Each hypothesis is needed.* Four maps, each failing exactly one hypothesis:

| Set | Map | Fails | Why no fixed point |
|---|---|---|---|
| $(0, 1)$ | $x \mapsto x / 2$ | compactness (not closed) | $x / 2 = x$ forces $x = 0 \notin (0, 1)$ |
| $\{0, 1\}$ | $x \mapsto 1 - x$ | convexity | it swaps the two points |
| $[0, \infty)$ | $x \mapsto x + 1$ | compactness (not bounded) | $x + 1 \ne x$ |
| $[0, 1]$ | $x \mapsto 1$ if $x < \tfrac12$, else $0$ | continuity | it jumps over the diagonal |

In each row the other hypotheses hold: $x/2$ is continuous on the convex set $(0, 1)$ and maps it into itself; the swap is continuous on the compact set $\{0, 1\}$; and so on.

*A fixed point by hand.* $f(x) = (x + 1)/3$ maps $[0, 1]$ into $[\tfrac13, \tfrac23] \subseteq [0, 1]$ and is continuous, so the theorem applies. Solving $(x + 1)/3 = x$ gives $x = \tfrac12$, and since $f$ has slope $\tfrac13 \ne 1$ this is the only fixed point.

### Warm-up

Find the fixed points of $g(x) = 1 - x/2$ on $[0, 1]$ and check that the theorem applies.

**Solution.** $g$ is continuous and maps $[0, 1]$ onto $[\tfrac12, 1] \subseteq [0, 1]$; $[0, 1]$ is nonempty, compact and convex. $1 - x/2 = x$ gives $x = \tfrac23$, the unique fixed point.

### Transfer

In the closed unit disk of $\mathbb{R}^2$, consider (i) the map $x \mapsto -\tfrac12 x$, (ii) the translation $x \mapsto x + (\tfrac12, 0)$, and (iii) the map $x \mapsto \tfrac12 x + (\tfrac12, 0)$. For each, decide whether `brouwer_fixedPoint_closedBall` applies and find the fixed points.

**Solution.** (i) $|-\tfrac12 x| \le \tfrac12$, so the disk maps into itself and the theorem applies; $-\tfrac12 x = x$ forces $x = 0$, the unique fixed point. (ii) The point $(1, 0)$ goes to $(\tfrac32, 0)$, outside the disk, so the map is not a self-map and the theorem does not apply; indeed $x + (\tfrac12, 0) = x$ has no solution. (iii) $|\tfrac12 x + (\tfrac12, 0)| \le \tfrac12 |x| + \tfrac12 \le 1$, so it is a continuous self-map and the theorem applies; $\tfrac12 x + (\tfrac12, 0) = x$ gives $x = (1, 0)$, a fixed point on the boundary.

### Where it is checked

The [closed-ball tests](../../../MathlibExtTest/Topology/FixedPoint/Brouwer.lean) (namespace `MathlibExtTest.Topology.FixedPoint.Brouwer`) apply the unit-ball theorem in dimension two (`halfNeg_two_fixedPoint`) and check uniqueness for the contraction in any dimension (`halfNeg_fixedPoint_eq_zero`), as well as dimension zero (`dimZero_fixedPoint`, `dimZero_every_point_fixed`). The [compact convex set tests](../../../MathlibExtTest/Analysis/Convex/BrouwerFixedPoint.lean) (namespace `MathlibExtTest.Analysis.Convex.BrouwerFixedPoint`) apply the general theorem to $(x+1)/3$ and identify its unique fixed point (`affine_interval_fixedPoint`, `affine_interval_fixed_iff`). They also check the two-vertex simplex, the compactness and convexity counterexamples `halveIoo_boundary` and `swapPair_boundary`, the unbounded ray, and the discontinuous jump.

## Week 14: correspondences and economic equilibrium

### Objectives

- State Kakutani's theorem with its hypotheses on values and graph, and give a counterexample for each.
- State Nash's theorem for finite games, compute the mixed equilibrium of matching pennies, and know that the Atlas proof uses Brouwer's theorem.
- State the existence theorems for exchange economies in demand form; verify their hypotheses on a named economy; distinguish free-disposal equilibrium from exact market clearing.
- Compare an exchange equilibrium with a mixed Nash equilibrium.

### Prerequisites

- `MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self` ([source](../../../MathlibExt/Analysis/Convex/KakutaniFixedPoint.lean), [page](../../../blueprint/roadmap/Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)): $K$ nonempty, compact and convex in a finite-dimensional real normed space; for $x \in K$, $\Phi(x)$ is nonempty, convex and contained in $K$; the graph $\{(x, y) : x \in K,\ y \in \Phi(x)\}$ is closed. Then $x \in \Phi(x)$ for some $x \in K$.
- `MathlibExt.GameTheory.MixedNashExistence.expectedPayoff`, `.IsMixedNash` ([page](../../../blueprint/roadmap/GameTheory/noncooperative-games/nash-s-theorem/is-mixed-nash.md)) and `.exists_isMixedNash` ([source](../../../MathlibExt/GameTheory/MixedNashExistence.lean), [page](../../../blueprint/roadmap/GameTheory/noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)): finitely many players, each with a finite nonempty action set and real payoffs, have a mixed profile, one point of `Convexity.StdSimplex ℝ (A i)` per player, from which no player gains by switching to another mixed strategy.
- In `MathlibExt.Economics.ExchangeEquilibriumExistence` ([source](../../../Domains/Economics/ExchangeEquilibriumExistence.lean), [topic](../../../blueprint/roadmap/Economics/general-equilibrium/existence-of-competitive-equilibrium/README.md); the file is in the `Domains` library although the namespace starts with `MathlibExt`): `priceSimplex`, `ExchangeEconomy`, `ExchangeEconomy.excessDemand`, `ExchangeEconomy.IsFreeDisposalEquilibrium` ([page](../../../blueprint/roadmap/Economics/general-equilibrium/existence-of-competitive-equilibrium/is-free-disposal-equilibrium.md)), `ExchangeEconomy.exists_isFreeDisposalEquilibrium` ([page](../../../blueprint/roadmap/Economics/general-equilibrium/existence-of-competitive-equilibrium/exists-is-free-disposal-equilibrium.md)) and `ExchangeEconomy.exists_excessDemand_eq_zero` ([page](../../../blueprint/roadmap/Economics/general-equilibrium/existence-of-competitive-equilibrium/exists-excess-demand-eq-zero.md)).

### Lesson

*Correspondences.* A best response need not be unique, so game theory uses *correspondences* $\Phi$, which assign a set to each point. Kakutani's theorem (Kakutani 1941) is Brouwer's theorem for correspondences: with nonempty convex values in $K$ and a closed graph, some $x$ lies in its own image. Two boundary cases show that the value conditions cannot be dropped.

- *Nonconvex value.* On $[0, 1]$ let $\Phi(x) = \{y \in [0, 1] : |y - x| \ge \tfrac13\}$. Its graph is closed and every value is nonempty, but $\Phi(\tfrac12) = [0, \tfrac16] \cup [\tfrac56, 1]$ is not convex, and no $x$ satisfies $|x - x| \ge \tfrac13$.
- *Empty value.* Let $\Phi(x) = \{y \in [0, 1] : y \ge x + \tfrac12\}$. Its graph is closed and its values are convex, but $\Phi(1) = \emptyset$, and no $x$ satisfies $x \ge x + \tfrac12$.

*Nash equilibrium.* In matching pennies, Row wins $1$ from Column if their coins match and loses $1$ otherwise. Let Row play heads with probability $p$ and Column with probability $q$. Row's expected payoff is

$$pq + (1 - p)(1 - q) - p(1 - q) - (1 - p)q = (2p - 1)(2q - 1),$$

and Column's is its negative. If $q > \tfrac12$, Row's payoff increases in $p$, so Row's best response is $p = 1$; if $q < \tfrac12$ it is $p = 0$; at $q = \tfrac12$ Row is indifferent. Symmetrically for Column. At $p = q = \tfrac12$ both payoffs are $0$ whatever either player deviates to, so no deviation gains: this is a mixed Nash equilibrium, and the best-response analysis shows it is the only one. No pure profile is an equilibrium, since at each one the loser gains by switching ([page](../../../blueprint/roadmap/GameTheory/noncooperative-games/nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md)). Atlas proves `exists_isMixedNash` by applying Brouwer's theorem to Nash's map, which shifts probability toward actions that beat the current payoff, on the product of the players' simplices; Kakutani's theorem is not used.

*Exchange economies in demand form.* Consumers $I$ and goods $L$, both finite; consumer $i$ owns the endowment $e_i \in \mathbb{R}^L$ and demands $d_i(p) \in \mathbb{R}^L$ at prices $p$ in the price simplex. The *excess demand* is $z(p) = \sum_i (d_i(p) - e_i)$. A *free-disposal equilibrium* is a $p$ in the simplex with $z(p) \le 0$ and $p_l = 0$ whenever $z_l(p) < 0$: no good is over-demanded, and any good left over is free. `exists_isFreeDisposalEquilibrium` proves one exists when there is at least one good and every demand is continuous on the closed simplex and exhausts the budget, $p \cdot d_i(p) = p \cdot e_i$ (Gale 1955, Nikaido 1956, Debreu 1956). `exists_excessDemand_eq_zero` adds *boundary desirability*, $p_l = 0 \Rightarrow z_l(p) > 0$, and concludes that some strictly positive price clears every market exactly. Demand is taken as given: deriving it from preferences is outside the theorem.

*A named economy with an interior equilibrium.* Two goods; two consumers, each endowed with one unit of each good. At prices $p = (p_0, p_1)$ each consumer trades along the direction $\tau(p) = (p_1, -p_0)$, which costs nothing at those prices ($p \cdot \tau(p) = p_0 p_1 - p_1 p_0 = 0$), buying $\tfrac12 - p_0$ units of it:

$$d_i(p) = (1, 1) + (\tfrac12 - p_0)(p_1, -p_0).$$

Each demand is a polynomial in $p$, hence continuous, and $p \cdot d_i(p) = p \cdot (1, 1) = p \cdot e_i$, so the budget is exhausted. Excess demand is $z(p) = 2(\tfrac12 - p_0)(p_1, -p_0)$. On the simplex: if $p_0 < \tfrac12$ then $z_0 > 0$; if $p_0 > \tfrac12$ then $z_1 = 2(p_0 - \tfrac12) p_0 > 0$; at $p = (\tfrac12, \tfrac12)$, $z = 0$. So $(\tfrac12, \tfrac12)$ is the unique free-disposal equilibrium, and there markets clear exactly. Boundary desirability holds: at $p_0 = 0$, $z_0 = 2 \cdot \tfrac12 \cdot 1 = 1 > 0$; at $p_1 = 0$ (so $p_0 = 1$), $z_1 = 2 \cdot \tfrac12 \cdot 1 = 1 > 0$. Both theorems apply. The price $(\tfrac13, \tfrac23)$ is not an equilibrium: $z_0 = 2 \cdot \tfrac16 \cdot \tfrac23 = \tfrac29 > 0$.

*A named economy with only free disposal.* In `E2`, one consumer endowed with one unit of each good demands $d(p) = (1+p_1,\,1-p_0)$. Demand is continuous and exhausts the budget: $p_0p_1-p_1p_0=0$. The free-disposal theorem applies. Excess demand is $z(p)=(p_1,-p_0)$, so $z\le0$ forces $p_1=0$ and hence $p=(1,0)$. There $z=(0,-1)$: good $1$ is in excess supply and costs zero. No normalized price clears both markets because $z=0$ would require $p_0=p_1=0$. Boundary desirability fails for good $1$ at $(1,0)$, so the exact-clearing theorem does not apply.

*Exchange equilibrium versus mixed Nash equilibrium.* Both theorems are proved from Brouwer's theorem on simplices, and both are pure existence statements. They differ in what is unknown and what is assumed.

| | Mixed Nash equilibrium | Exchange equilibrium |
|---|---|---|
| Unknown | one mixed strategy per player, a point of a product of simplices | one normalized price vector, a point of one simplex |
| Behavior | derived inside the theorem from the payoffs | given from outside as demand functions |
| Hypotheses | finitely many players and actions, nonempty action sets | continuity of demand on the closed simplex and budget exhaustion; for exact clearing, boundary desirability |
| Equilibrium condition | no unilateral deviation gains | no good over-demanded, leftover goods free (or exact clearing) |

Neither theorem is derived from the other in Atlas, and neither says how to compute its equilibrium. Papadimitriou's chapter explains why that last question is hard for Nash equilibria; that complexity result is not formalized here.

### Warm-up

For the interior-equilibrium economy, compute both consumers' demands at $p = (\tfrac12, \tfrac12)$ and check market clearing and Walras' law $p \cdot z(p) = 0$ at $p = (\tfrac14, \tfrac34)$.

**Solution.** At $(\tfrac12, \tfrac12)$, $\tfrac12 - p_0 = 0$, so each consumer demands $(1, 1)$, its endowment: total demand $(2, 2)$ equals total endowment, $z = 0$. At $(\tfrac14, \tfrac34)$: $z = 2 \cdot \tfrac14 \cdot (\tfrac34, -\tfrac14) = (\tfrac38, -\tfrac18)$, and $p \cdot z = \tfrac14 \cdot \tfrac38 - \tfrac34 \cdot \tfrac18 = \tfrac{3}{32} - \tfrac{3}{32} = 0$. Since $z_0 > 0$, this price is not an equilibrium.

### Transfer

Two consumers with fixed-proportion (Leontief) tastes: consumer $A$ owns $(1, 0)$ and wants goods in the ratio $(2, 1)$; consumer $B$ owns $(0, 1)$ and wants them in the ratio $(1, 2)$. With wealth $p \cdot e_i$, demand is $d_i(p) = \dfrac{p \cdot e_i}{p \cdot v_i}\, v_i$ for the ratio vector $v_i$. Show that the existence theorem for free-disposal equilibrium applies, find all free-disposal equilibria, and decide which clear exactly.

**Solution.** On the simplex $p \cdot v_A = 2p_0 + p_1 \ge 1$ and $p \cdot v_B = p_0 + 2p_1 \ge 1$, so the demands are continuous there, and $p \cdot d_i(p) = p \cdot e_i$. Write $p = (t, 1 - t)$. Then $d_A = \frac{t}{1 + t}(2, 1)$ and $d_B = \frac{1 - t}{2 - t}(1, 2)$, and

$$z_0(t) = \frac{2t}{1 + t} + \frac{1 - t}{2 - t} - 1.$$

The denominator $(1+t)(2-t)$ is positive and the numerator simplifies to $(1-t)(2t-1)$. At $t = \tfrac12$: $\tfrac23 + \tfrac13 - 1 = 0$, and by Walras' law $z_1 = 0$ too, so $(\tfrac12, \tfrac12)$ clears exactly. At $t = 1$: $d_A = (1, \tfrac12)$, $d_B = (0, 0)$, $z = (0, -\tfrac12)$: good $1$ is in excess supply at price $0$, a free-disposal equilibrium that does not clear. Symmetrically, at $t = 0$, $z = (-\tfrac12, 0)$, another one. For $0 < t < \tfrac12$, $z_0(t) < 0$ with $p_0 > 0$ (for example $t = \tfrac14$ gives $z_0 = \tfrac25 + \tfrac37 - 1 < 0$), which free disposal forbids; for $\tfrac12 < t < 1$, $z_0(t) > 0$ (for example $t = \tfrac34$ gives $\tfrac67 + \tfrac15 - 1 > 0$). So there are exactly three free-disposal equilibria, $(1, 0)$, $(\tfrac12, \tfrac12)$ and $(0, 1)$, and only the interior one clears exactly. Boundary desirability fails ($z_0 = -\tfrac12$ at $p_0 = 0$). It is this hypothesis that would exclude corner equilibria: a zero-price good would have strictly positive excess demand, contradicting free disposal. The theorem's conclusion is existence, not uniqueness. This economy is worked by hand only.

### Where it is checked

[MathlibExtTest/Analysis/Convex/KakutaniBoundary.lean](../../../MathlibExtTest/Analysis/Convex/KakutaniBoundary.lean) (namespace `MathlibExtTest.Analysis.Convex.KakutaniBoundary`): `halfInterval_kakutani` (Kakutani applied to $x \mapsto [x/2, \tfrac12]$, with fixed-point set $[0, \tfrac12]$ by `fixedSet_halfInterval`), `farPoint_boundary` (nonconvex value) and `lateInterval_boundary` (empty value). The base file [MathlibExtTest/Analysis/Convex/KakutaniFixedPoint.lean](../../../MathlibExtTest/Analysis/Convex/KakutaniFixedPoint.lean) has a second nonconvex example. [DomainsTest/Economics/ExchangeEquilibriumExistence.lean](../../../DomainsTest/Economics/ExchangeEquilibriumExistence.lean) (namespace `MathlibExtTest.Economics.ExchangeEquilibriumExistence`): `symmetricEconomy` with `symmetricEconomy_exists_isFreeDisposalEquilibrium`, `symmetricEconomy_isFreeDisposalEquilibrium_iff`, `symmetricEconomy_equilibrium_price`, `symmetricEconomy_not_equilibrium_third`, `symmetricEconomy_desirability` and `symmetricEconomy_exists_clearing`; `E2` with `E2_isFreeDisposalEquilibrium_iff`, `E2_equilibrium_price`, `E2_excess_supply`, `E2_no_clear` and `E2_not_desirability`. Matching pennies and the Leontief economy are argued in the text; `exists_isMixedNash` is used as stated.
