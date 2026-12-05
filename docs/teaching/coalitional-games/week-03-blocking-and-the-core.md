# Week 3. Blocking and the core

A coalition rejects a proposal when it can do better for every one of its members on its own. With transferable payoff that comparison collapses to one inequality between numbers, but only if "better", "on its own" and "coalition" are read the way Osborne and Rubinstein read them. This week proves the collapse and shows what goes wrong with each misreading.

**Objectives.** After this week you can find every coalition that blocks a proposal, build an exact-division witness for it, prove that blocking by a nonempty coalition is the inequality $v(S) > x(S)$, and explain why the empty coalition, weak improvement and tight coalitions must be excluded.

**Uses.** Exact feasibility (2.2), coalitional bounds and efficiency (2.6).

**Sources.** OR Definition 258.2 and the paragraph after it, pp. 258–259; Example 259.1 (three-player majority game); Exercise 261.2 (zero-sum games). Scarf's blocking definition for the library's NTU games: H. E. Scarf, "The Core of an N Person Game," *Econometrica* 35(1) (1967), 50–69, pp. 50–51.

## Lesson

**3.1 Definition (OR 258.2).** The *core* is the set of feasible payoff profiles $x$ for which there is no coalition $S$ and $S$-feasible vector $(y_i)_{i \in S}$ with $y_i > x_i$ for all $i \in S$. We say such an $S$ *blocks* $x$. OR's coalitions are nonempty (Definition 257.1).

> **Theorem 3.2 (ATLAS; course proof).** Let $S$ be nonempty. Then $S$ blocks $x$ if and only if $v(S) > x(S)$. When $v(S) > x(S)$, the vector $y_i = x_i + (v(S) - x(S))/|S|$ is an exact witness: $y(S) = v(S)$ and $y_i > x_i$ for all $i \in S$.

> **Corollary 3.3 (course proof).** The core is $\{x : x(N) = v(N),\ x(S) \ge v(S) \text{ for every coalition } S\}$, the feasible coalitionally rational profiles of Week 2.

OR calls this description "obviously equivalent". In ATLAS it is the definition: `MathlibExt.GameTheory.BondarevaShapleyWanted.IsCoreAllocation v x` holds when $\sum_i x_i = v(N)$ and $v(S) \le x(S)$ for every finite coalition $S$, the empty one included (where both sides are $0$) (**ATLAS**).

**The empty coalition.** Read literally, Definition 3.1 lets $S = \varnothing$ block everything: the empty vector is $\varnothing$-feasible, since $y(\varnothing) = 0 = v(\varnothing)$, and "$y_i > x_i$ for all $i \in \varnothing$" holds vacuously. The restriction to nonempty coalitions is what makes the core nonempty in any game at all. ATLAS's `MathlibExt.GameTheory.NTUGame.Blocks` builds the restriction into the definition, a coalition blocks only if it is nonempty, and `MathlibExt.GameTheory.NTUGame.not_blocks_empty` records that $\varnothing$ never blocks, even when every vector is feasible for it (**ATLAS**).

**Waste-allowing formulations.** ATLAS states blocking for games without transferable payoff, where the TU game enters through the disposal-feasible sets of Week 2. `MathlibExt.GameTheory.ShapleyValue.CoopGame.blocks_toNTUGame_iff` says that a finite coalition $S$ blocks $x$ in the embedding exactly when $\sum_{i \in S} x_i < v(S)$, and `MathlibExt.GameTheory.ShapleyValue.CoopGame.mem_core_toNTUGame_iff` that the core of the embedding is the set of $x$ satisfying `IsCoreAllocation` (**ATLAS**). The two formulations give the same core even though the embedding allows the grand coalition to dispose of worth: Proposition 2.6 forces efficiency. Theorem 3.2 is the sharper exact-division statement, in which the improving vector divides $v(S)$ exactly: `MathlibExt.GameTheory.ShapleyValue.CoopGame.blocks_iff_exact_division` says that $S$ blocks $x$ in the embedding exactly when $S$ is nonempty and some $y$ has $\sum_{i \in S} y_i = v(S)$ and $x_i < y_i$ for every $i \in S$ ([ExactCoalitionBlocking.lean](../../../MathlibExt/GameTheory/ExactCoalitionBlocking.lean)). With `blocks_toNTUGame_iff` this is Theorem 3.2 (**ATLAS**).

> **Proposition 3.4 (ATLAS; course proof).** The core is the intersection of finitely many closed half-spaces and one hyperplane, so it is a closed convex polyhedron, possibly empty.

In ATLAS: `MathlibExt.GameTheory.BondarevaShapleyWanted.setOf_isCoreAllocation_eq` writes the core as the hyperplane $\sum_i x_i = v(N)$ intersected with one closed half-space $v(S) \le x(S)$ per coalition, and `MathlibExt.GameTheory.BondarevaShapleyWanted.isClosed_setOf_isCoreAllocation` and `MathlibExt.GameTheory.BondarevaShapleyWanted.convex_setOf_isCoreAllocation` give closedness and convexity (**ATLAS**; [ImputationsAndCore.lean](../../../MathlibExt/GameTheory/ImputationsAndCore.lean)). "Polyhedron" here means that explicit finite intersection.

> **Proposition 3.5 (OR Exercise 261.2; ATLAS; course proof).** Call $v$ *zero-sum* if $v(S) + v(N \setminus S) = v(N)$ for every $S$. A zero-sum game that is not additive has an empty core.

In ATLAS it is `MathlibExt.GameTheory.BondarevaShapleyWanted.not_exists_isCoreAllocation_of_zeroSum`, with the zero-sum condition as a hypothesis and "not additive" as `¬ IsAdditive v`; its two steps are `MathlibExt.GameTheory.BondarevaShapleyWanted.IsCoreAllocation.charFun_eq_sum_of_zeroSum` (a core allocation is exact on every coalition) and `MathlibExt.GameTheory.BondarevaShapleyWanted.IsCoreAllocation.isAdditive_of_zeroSum` (**ATLAS**; [AdditiveGames.lean](../../../MathlibExt/GameTheory/AdditiveGames.lean)).

**Coalitions, not strategies.** A Nash equilibrium of a strategic game asks whether a single player gains by changing strategy, and ATLAS's `MathlibExt.GameTheory.isKResilient_one_iff_isPureNash` identifies 1-resilience with pure Nash equilibrium for cost games (**ATLAS**). Blocking in a coalitional game involves no strategies: it compares a coalition's worth with what the proposal gives its members.

## Exercises

1. **(a)** In OR Example 259.1, $N = \{1, 2, 3\}$, $v(N) = 1$, $v(S) = \alpha$ for $|S| = 2$ and $v(\{i\}) = 0$. Take $\alpha = 2/3$ and $x = (1/2, 1/2, 0)$. Find every blocking coalition and give an exact witness for one of them.
2. **(a)** In the same game with $\alpha = 2/3$, show that $x = (1/3, 1/3, 1/3)$ is not blocked, although every pair has $x(S) = v(S)$.
3. **(b)** Let $N = \{1, 2, 3, 4\}$, $v(N) = 4$, $v(\{1, 2, 3\}) = 3.3$, and $v(S) = 0$ for every other coalition. Show that $x = (1, 1, 1, 1)$ is an imputation that no coalition of size at most 2 blocks, find the coalition that blocks it, and exhibit a core element.
4. **(b)** Replace "$y_i > x_i$ for all $i \in S$" in Definition 3.1 by "$y_i \ge x_i$ for all $i \in S$". Show that under this definition every game with at least one player has an empty core.
5. **(c)** Prove Theorem 3.2 and Corollary 3.3.
6. **(c)** Prove that the core of OR Example 259.1 is nonempty if and only if $\alpha \le 2/3$.
7. **(c)** Prove Proposition 3.5.

## Solutions

1. $x(\{1, 3\}) = x(\{2, 3\}) = 1/2 < 2/3$, while $x(\{1, 2\}) = 1 \ge 2/3$, singletons get at least $0$ and $x(N) = 1$. So $\{1, 3\}$ and $\{2, 3\}$ block. For $S = \{1, 3\}$ the gap is $1/6$, and $y = (1/2 + 1/12, 0 + 1/12) = (7/12, 1/12)$ divides $v(S) = 2/3$ exactly and improves both members.
2. Every pair has $x(S) = 2/3 = v(S)$; singletons have $1/3 \ge 0$; $x(N) = 1$. No nonempty coalition has $v(S) > x(S)$, so by Theorem 3.2 none blocks. Equality does not block: a witness would need $y(S) = x(S)$ with $y_i > x_i$ on all of $S$, which is impossible.
3. $x(N) = 4 = v(N)$ and $x_i = 1 \ge 0$, so $x$ is an imputation; every coalition of size at most 2 has worth $0 \le x(S)$. The triple $\{1, 2, 3\}$ has $x(S) = 3 < 3.3$ and blocks. The profile $(1.1, 1.1, 1.1, 0.7)$ is in the core: it sums to $4$, gives $\{1,2,3\}$ exactly $3.3$, and every other coalition has worth $0$ or is $N$. Checking singletons and pairs is not enough.
4. Take $S = N$ (nonempty when there is a player) and $y = x$. Then $y$ is $N$-feasible because $x$ is feasible, and $y_i \ge x_i$ for every $i$. So every feasible $x$ is "blocked" and the core is empty. (With no players there is no nonempty coalition, so nothing blocks and the empty profile is in the core.) The usual weak variant asks for $y_i \ge x_i$ for all members and $y_j > x_j$ for at least one; with transferable payoff it is again equivalent to $v(S) > x(S)$.
5. Theorem 3.2: if $S$ blocks with witness $y$, summing $y_i > x_i$ over the nonempty $S$ gives $v(S) = y(S) > x(S)$. Conversely, with $\delta = (v(S) - x(S))/|S| > 0$, $y(S) = x(S) + |S| \delta = v(S)$ and $y_i = x_i + \delta > x_i$. Corollary 3.3: a feasible $x$ is unblocked iff no nonempty $S$ has $v(S) > x(S)$, i.e. iff $x(S) \ge v(S)$ for every nonempty $S$; the empty coalition satisfies $x(\varnothing) = 0 = v(\varnothing)$.
6. If $x$ is in the core, adding the three pair constraints gives $2x(N) \ge 3\alpha$, i.e. $2 \ge 3\alpha$. Conversely, if $\alpha \le 2/3$, $x = (1/3, 1/3, 1/3)$ gives each pair $2/3 \ge \alpha$, each singleton $1/3 \ge 0$, and $x(N) = 1$.
7. Let $x$ be in the core of a zero-sum game. For every $S$, $x(S) \ge v(S)$ and $x(N \setminus S) \ge v(N \setminus S) = v(N) - v(S)$. Adding, $v(N) = x(N) \ge v(N)$, so both inequalities are equalities: $v(S) = x(S)$ for every $S$. Then $v(S \cup T) = x(S \cup T) = x(S) + x(T) = v(S) + v(T)$ for disjoint $S, T$, so $v$ is additive, contradicting the hypothesis.

## Checked in Lean

- Theorem 3.2 and the equality case of Exercise 2: [ExactCoalitionBlocking.lean](../../../MathlibExtTest/GameTheory/ExactCoalitionBlocking.lean) builds an exact-division witness with `blocks_iff_exact_division` and checks that a singleton paid exactly its worth does not block.
- The empty coalition: `MathlibExt.GameTheory.NTUGame.not_blocks_empty`, used in [NontransferableUtility.lean](../../../MathlibExtTest/GameTheory/NontransferableUtility.lean), which also checks that the grand coalition blocks a wasteful profile.
- Corollary 3.3 is the definition `IsCoreAllocation` together with `mem_core_toNTUGame_iff`.
- Exercise 2: [ImputationsAndCore.lean](../../../MathlibExtTest/GameTheory/ImputationsAndCore.lean) checks that $(1/3, 1/3, 1/3)$ is a core allocation of OR Example 259.1 with $\alpha = 2/3$, uses convexity to average two core allocations, and checks that the core is closed even when empty and that with no players every profile is a core allocation.
- Proposition 3.5: [AdditiveGames.lean](../../../MathlibExtTest/GameTheory/AdditiveGames.lean) checks that the three-player majority game is zero-sum and not additive, so its core is empty, and that an additive game is zero-sum with a core allocation exact on every coalition.
- Exercise 3: the test file [ExactCoalitionBlocking.lean](../../../MathlibExtTest/GameTheory/ExactCoalitionBlocking.lean) checks, for the four-player game with $v(N) = 4$ and $v(\{1, 2, 3\}) = 3.3$ (written with players `0, 1, 2, 3`), that $(1, 1, 1, 1)$ is an imputation, that no coalition of at most two players blocks it, that $\{1, 2, 3\}$ blocks it through the exact division $(11/10, 11/10, 11/10)$ and is the only blocking coalition, so it is not a core allocation, and that $(1.1, 1.1, 1.1, 0.7)$ is a core allocation. These are checked examples in a test file, not exported declarations.
- Exercises 1, 4 and 6 have written solutions only.

## Boundary mistakes

- **Allowing the empty coalition to block.** It blocks everything vacuously; coalitions are nonempty.
- **Weak improvement for every member.** It lets $N$ block every feasible profile (Exercise 4).
- **Treating equality $x(S) = v(S)$ as blocking.** A tight coalition does not block (Exercise 2).
- **Checking only singletons and pairs.** Exercise 3 is blocked only by a triple.
- **Confusing a blocking coalition with a profitable strategy deviation.** There are no strategies in a coalitional game; Nash-style incentive checks do not apply.
