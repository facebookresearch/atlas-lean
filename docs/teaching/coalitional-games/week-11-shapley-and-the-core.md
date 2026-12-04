# Week 11. Shapley allocations inside and outside the core

The Shapley value is an average of marginal vectors, and the core is convex. Two statements follow, and they should not be confused. (A) If every marginal vector is in the core, so is the Shapley value. (B) A nonempty core need not contain the Shapley value: the core can be nonempty, even a single point, and the Shapley value can sit outside it. This week proves (A) for convex games, refutes "nonempty core, so the Shapley value is in it" with two published examples, and contrasts them with graph games, where that implication does hold although not every marginal vector is in the core.

**Objectives.** After this week you can prove that the Shapley value of a convex game is a core allocation, decide for each order whether its marginal vector is in the core, use two published counterexamples to refute "a nonempty core contains the Shapley value", and explain why graph games satisfy that implication without satisfying the hypothesis of (A).

**Uses.** The subset formula as an average (5.3), Bondareva–Shapley (9.1), marginal vectors of convex games (10.3).

**Sources.** OR Exercise 295.5, p. 295 (convex games); OR Example 294.3, p. 294 (one seller, two buyers); AGT §15.6.1, pp. 403–404 and Example 15.24; DP Theorem 1 and Lemmas 1–2, p. 259.

## Lesson

> **Theorem 11.1 (OR Exercise 295.5; ATLAS; course proof).** If $v$ is convex, $\varphi(v)$ is in the core.

Proof idea: $\varphi(v) = \frac{1}{n!} \sum_\pi m^\pi$ (Definition 291.2), each $m^\pi$ is in the core (Theorem 10.3), and the core is convex (Proposition 3.4). AGT p. 403 states the cost version: for submodular cost games every incremental cost sharing, and so the Shapley value, is in the core. In ATLAS the theorem is `MathlibExt.GameTheory.ShapleyValue.CoopGame.IsConvex.isCoreAllocation_shapleyFormula`, with the marginal-form version `isCoreAllocation_shapleyFormula_of_isSupermodularOn` (**ATLAS**; [ConvexGame.lean](../../../MathlibExt/GameTheory/ConvexGame.lean)).

**One order and the average.** In a convex game every order gives a core allocation and so does their average. In a game that is not convex, some orders can give core allocations and others not, and the average can fall outside the core even when some order lands inside it (Exercise 4).

**Two counterexamples to "nonempty core, so Shapley is in it".**

1. **AGT Example 15.24.** The facility location cost game of Example 15.2 has a nonempty core (Example 15.4), but $\varphi = (23/6, 11/6, 7/3)$ charges $\{b, c\}$ a total of $25/6 > 4 = c(\{b, c\})$. ATLAS proves this for AGT's table: `MathlibExt.GameTheory.FacilityCostShapley.exists_isGammaCore_and_not_isGammaCore_shapleyFormula`, with `MathlibExt.GameTheory.FacilityCostShapley.not_isGammaCore_shapleyFormula_facilityCost` for $\varphi$ alone (**ATLAS**; [FacilityCostShapley.lean](../../../MathlibExt/GameTheory/FacilityCostShapley.lean)); [the test file](../../../MathlibExtTest/GameTheory/FacilityCostShapley.lean) checks the overcharge of $\{b, c\}$, $25/6$ against $4$.
2. **OR Example 294.3.** On $\{1, 2, 3\}$ let $v(N) = v(\{1, 2\}) = v(\{1, 3\}) = 1$ and $v(S) = 0$ otherwise. The core is $\{(1, 0, 0)\}$ and $\varphi = (2/3, 1/6, 1/6)$. This is the voting game $[3; 2, 1, 1]$ of the Week 13 capstone, where ATLAS proves both facts: `MathlibExt.GameTheory.WeightedVotingExamples.isCoreAllocation_vetoGame_iff` and `MathlibExt.GameTheory.WeightedVotingExamples.not_isCoreAllocation_shapleyFormula_vetoGame` (**ATLAS**).

**A contrasting positive case: graph games.** In the graph game of a weighted graph, the worth of a coalition is the total weight of the edges with both endpoints in it (DP §1). ATLAS proves that the Shapley payoff of each vertex is half its weighted degree (`MathlibExt.GameTheory.GraphGame.WeightedGraph.shapleyFormula_toGame`) and that it lies in the core exactly when every cut has nonnegative weight (`MathlibExt.GameTheory.GraphGame.WeightedGraph.isCoreAllocation_shapleyFormula_iff`), which is also exactly when the core is nonempty (`MathlibExt.GameTheory.GraphGame.WeightedGraph.exists_isCoreAllocation_iff`) (**ATLAS**; DP Theorem 1, Lemmas 1–2). Here "nonempty core, so Shapley is in it" is true, a special property of this class. It does not come from (A): in the triangle with $w_{12} = 2$, $w_{13} = 2$, $w_{23} = -1$, every cut is nonnegative and the Shapley payoff $(2, 1/2, 1/2)$ is in the core, but the order $1, 2, 3$ pays $(0, 2, 1)$, which $\{1, 3\}$ blocks ($v(\{1, 3\}) = 2 > 1$). Week 14 shows that deciding whether *some* cut is negative is NP-complete, so deciding whether *every* cut is nonnegative is coNP-complete.

> **Proposition 11.2 (ATLAS; course proof).** A graph game with nonnegative edge weights is convex.

In ATLAS it is `MathlibExt.GameTheory.GraphGame.WeightedGraph.isConvex_toGame`, with the marginal form `MathlibExt.GameTheory.GraphGame.WeightedGraph.isSupermodularOn_toGame`; the step it rests on, $\Delta_i(S) = \sum_{j \in S} w_{ij}$ for $i \notin S$, is `MathlibExt.GameTheory.GraphGame.WeightedGraph.toGame_marginal` (**ATLAS**; [WeightedGraphGameConvex.lean](../../../MathlibExt/GameTheory/WeightedGraphGameConvex.lean)).

## Exercises

1. **(a)** Decide whether each of the six marginal vectors of AGT Example 15.2 lies in its cost core.
2. **(a)** Let $v = u_{\{1,2\}} + 2u_N - u_{\{3\}}$ on $\{1, 2, 3\}$ (convex by Week 10, Exercise 5). Compute $\varphi(v)$ from the dividends and check that it is in the core.
3. **(b)** For OR Example 294.3, find the core and $\varphi$, and name a coalition that rejects $\varphi$.
4. **(b)** In the game of Exercise 3, compute the marginal vector of the order $1, 2, 3$ and of the order $2, 1, 3$. Which is in the core? Is their average?
5. **(c)** Prove Theorem 11.1.
6. **(c)** Prove Proposition 11.2, and give a graph with one negative edge whose game is not convex.
7. **(b)** For the triangle with $w_{12} = 2$, $w_{13} = 2$, $w_{23} = -1$, compute all six marginal vectors, decide which are in the core, and check that their average, the half-degree payoff, is.

## Solutions

1. With $c$ as in Week 4: $abc \mapsto (4, 2, 2)$ and $cba \mapsto (4, 1, 3)$ are in the core (Week 9, Exercise 1). $acb$: $a$ pays $4$, $c$ pays $7 - 4 = 3$, $b$ pays $8 - 7 = 1$, giving $(4, 1, 3)$ again. $bac$: $b$ pays $3$, $a$ pays $3$, $c$ pays $2$, giving $(3, 3, 2)$; $\{b, c\}$ is charged $5 > 4$, so it is outside. $bca$: $b$ $3$, $c$ $1$, $a$ $4$: $(4, 3, 1)$; $\{b, c\}$ is charged $4 \le 4$, $\{a, b\}$ $7 > 6$: outside. $cab$: $c$ $3$, $a$ $4$, $b$ $1$: $(4, 1, 3)$, inside. Four orders give core vectors and two do not; their average is AGT's $\varphi$, which is outside.
2. Dividends: $\alpha_{\{1,2\}} = 1$, $\alpha_N = 2$, $\alpha_{\{3\}} = -1$. By Theorem 7.3, $\varphi_1 = \varphi_2 = \tfrac12 + \tfrac23 = \tfrac76$ and $\varphi_3 = \tfrac23 - 1 = -\tfrac13$; total $2 = v(N)$. Core check: $v(\{3\}) = -1 \le -\tfrac13$; $v(\{1\}) = v(\{2\}) = 0$; $v(\{1, 2\}) = 1 \le \tfrac73$; $v(\{1, 3\}) = v(\{2, 3\}) = -1 \le \tfrac56$. A negative Shapley payoff can be a core payoff.
3. Every winning coalition contains player 1, so $x_2 = x_3 = 0$ in the core (OR Exercise 261.1, proved in Week 12) and the core is $\{(1, 0, 0)\}$. $\varphi = (2/3, 1/6, 1/6)$ (OR p. 294). $\{1, 2\}$ is worth $1 > 2/3 + 1/6$; so is $\{1, 3\}$.
4. Order $1, 2, 3$: $(0, 1, 0)$, rejected by $\{1, 3\}$. Order $2, 1, 3$: $(1, 0, 0)$, the core point. Their average $(1/2, 1/2, 0)$ is rejected by $\{1, 3\}$ ($1/2 < 1$).
5. Each $m^\pi$ satisfies $m^\pi(N) = v(N)$ and $m^\pi(S) \ge v(S)$ (Theorem 10.3). Averaging preserves an equality and weak inequalities with nonnegative weights $1/n!$ summing to $1$, so $\varphi(N) = v(N)$ and $\varphi(S) \ge v(S)$.
6. In a graph game $\Delta_i(S) = \sum_{j \in S} w_{ij}$ for $i \notin S$, which increases with $S$ when all $w_{ij} \ge 0$; apply Theorem 10.2. With $w_{12} = 2$, $w_{13} = 2$, $w_{23} = -1$: $\Delta_2(\varnothing) = 0 > -1 = \Delta_2(\{3\})$, so the game is not convex. (Week 14 shows its cuts are all nonnegative, so its Shapley value is nevertheless in the core.)
7. Worths: singletons $0$, $v(\{1,2\}) = v(\{1,3\}) = 2$, $v(\{2,3\}) = -1$, $v(N) = 3$. Orders: $123 \mapsto (0, 2, 1)$, $132 \mapsto (0, 1, 2)$, $213 \mapsto (2, 0, 1)$, $231 \mapsto (4, 0, -1)$, $312 \mapsto (2, 1, 0)$, $321 \mapsto (4, -1, 0)$, written as payoffs to players $1, 2, 3$. The core requires $x_1 + x_2 \ge 2$, $x_1 + x_3 \ge 2$, $x_2 + x_3 \ge -1$, $x \ge 0$ and $x(N) = 3$. $(0, 2, 1)$ fails at $\{1, 3\}$ and $(0, 1, 2)$ at $\{1, 2\}$; $(2, 0, 1)$ and $(2, 1, 0)$ are in the core; $(4, 0, -1)$ and $(4, -1, 0)$ fail at a singleton. The average is $(12/6, 3/6, 3/6) = (2, 1/2, 1/2)$, the half-degree payoff, which is in the core.

## Checked in Lean

- Theorem 11.1 on the two-player complementarity game: [ConvexGame.lean](../../../MathlibExtTest/GameTheory/ConvexGame.lean) checks that its Shapley value $(1/2, 1/2)$, computed from the subset formula, is a core allocation, while one order alone pays $(0, 1)$.
- Counterexample 2: the Week 13 declarations above, and `shapleyFormula_market` in [ShapleyValueAxioms.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxioms.lean), which computes the same value for OR's worth table.
- The positive case: [WeightedGraphGameTests.lean](../../../MathlibExtTest/GameTheory/WeightedGraphGameTests.lean) checks a two-vertex graph with a negative edge (empty core, Shapley payoffs $-1$ each) and one with a positive edge (half-degrees in the core).
- Proposition 11.2 and Exercise 6: [WeightedGraphGameConvex.lean](../../../MathlibExtTest/GameTheory/WeightedGraphGameConvex.lean) checks a triangle with weights $1, 2, 3$ (convex, so every marginal vector and the Shapley value are core allocations) and the triangle with weights $2, 2, -1$ of Exercises 6–7: it is not convex, its nonnegativity hypothesis fails at exactly the negative edge, and its Shapley allocation is still a core allocation.
- Exercise 2: [ShapleyValueAxiomBridges.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxiomBridges.lean) checks $\varphi_1 = 7/6$ and $\varphi_3 = -1/3$ for the same game; its core check has a written solution only.
- Counterexample 1: [FacilityCostShapley.lean](../../../MathlibExtTest/GameTheory/FacilityCostShapley.lean) tests the cost table, the Shapley shares and the two core allocations.
- Exercise 3 is the Week 13 capstone game $[3; 2, 1, 1]$ under other names: `MathlibExt.GameTheory.WeightedVotingExamples.isCoreAllocation_vetoGame_iff` (the core is $\{(1, 0, 0)\}$), `MathlibExt.GameTheory.WeightedVotingExamples.shapleyFormula_vetoGame` ($\varphi = (2/3, 1/6, 1/6)$) and `MathlibExt.GameTheory.WeightedVotingExamples.shapleyFormula_vetoGame_rejected_AB` (the rejecting coalition) prove its solution ([WeightedVotingExamples.lean](../../../MathlibExt/GameTheory/WeightedVotingExamples.lean)).
- Exercises 1 and 4 and the six marginal vectors of Exercise 7 have written solutions only.

## Boundary mistakes

- **"The core is nonempty, so it contains the Shapley value."** False in AGT Example 15.24 and OR Example 294.3.
- **"The Shapley value is outside the core, so the core is empty."** OR Example 294.3 has a one-point core.
- **Generalizing from graph games.** For graph games the two conditions coincide (DP Lemmas 1–2); that is a theorem about graph games.
- **Equating one order with the average.** Exercise 4 has an order in the core whose average with another order is not.
