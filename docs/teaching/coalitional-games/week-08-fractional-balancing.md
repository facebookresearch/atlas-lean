# Week 8. Fractional balancing

Every partition of the players gives the grand coalition a test: can the blocks, working separately, earn more than $N$? A game can pass every partition test and still have an empty core. The missing tests are fractional: let each player split one unit of participation among several coalitions. This week shows that fractional tests are always necessary for a nonempty core, and Week 9 shows they are sufficient.

**Objectives.** After this week you can check whether a collection of weights is balanced, compute the weighted worth of a fractional cover, prove weak duality by interchanging sums, and exhibit a cohesive game that fractional weights show to have an empty core.

**Uses.** Coalition bounds force efficiency (2.6); the core as an inequality system (3.3).

**Sources.** OR §13.3, pp. 262–263 (balanced collections of weights, the time-sharing interpretation, Proposition 262.1 and the first half of its proof); OR Exercise 263.2; AGT Definition 15.5, p. 388; OR Example 260.3, p. 260 (majority game).

## Lesson

**8.1 Definition (OR p. 262; AGT 15.5).** A *balanced collection of weights* assigns $\lambda_S \ge 0$ to each nonempty coalition $S$ so that $\sum_{S \ni i} \lambda_S = 1$ for every player $i$. A game is *balanced* if $\sum_S \lambda_S v(S) \le v(N)$ for every balanced collection.

OR's interpretation (p. 262): each player has one unit of time to divide among the coalitions containing her; $S$ can be active for a fraction $\lambda_S$ of the time only if all its members are, and then earns $\lambda_S v(S)$. Read it as a fractional relaxation of coverage, not as a calendar. The coverage equations limit each player's total participation to one unit, but coalitions that share a member cannot literally be active at the same moment: in $[2; 1, 1, 1]$ the three pairs overlap pairwise, so running each for half a unit takes $3/2$ units of calendar time, although each player takes part for exactly one unit. A game is balanced when no fractional cover of the players has weighted worth above $v(N)$.

In ATLAS, `MathlibExt.GameTheory.ApproximateCore.IsBalancedWeights w` asks for $w(\varnothing) = 0$, $w(S) \ge 0$ and coverage $\sum_{S \ni j} w(S) = 1$; `MathlibExt.GameTheory.BondarevaShapleyWanted.IsBalanced v` quantifies over nonnegative weights on all coalitions, the empty one included; and `MathlibExt.GameTheory.ApproximateCore.isBalanced_iff_forall_isBalancedWeights` shows that the empty coalition's weight makes no difference, since $v(\varnothing) = 0$ (**ATLAS**).

> **Lemma 8.2 (ATLAS; course proof).** In a balanced collection every $\lambda_S \le 1$.

OR's definition takes the weights in $[0, 1]$; Lemma 8.2 says the upper bound is automatic once the coalitions are nonempty. In ATLAS it is `MathlibExt.GameTheory.ApproximateCore.IsBalancedWeights.le_one`, for every nonempty coalition (**ATLAS**; [IntegralBalancedWeights.lean](../../../MathlibExt/GameTheory/IntegralBalancedWeights.lean)).

> **Theorem 8.3 (weak duality; ATLAS; course proof).** If $x(S) \ge v(S)$ for every nonempty $S$ and $\lambda$ is a balanced collection, then $\sum_S \lambda_S v(S) \le x(N)$. In particular, a game with a nonempty core is balanced.

The proof interchanges two finite sums and is the first half of OR's proof of Proposition 262.1. ATLAS states it in cost orientation as `MathlibExt.GameTheory.ApproximateCore.IsBalancedWeights.total_le_weightedCost`: if `IsBalancedWeights w` and $x(S) \le c(S)$ for every $S$, then $x(N) \le \sum_S w(S)\, c(S)$, with no sign condition on $x$ ([CoreDualCertificate.lean](../../../MathlibExt/GameTheory/CoreDualCertificate.lean)). The worth form is the same inequality for $c = -v$ and $-x$ (**ATLAS**). It holds for every coalitionally rational $x$, feasible or not, which is what makes it a certificate tool: one $x$ bounds the weighted worth of every balanced collection.

> **Proposition 8.4 (ATLAS; course proof).** A collection of weights taking only the values $0$ and $1$ is balanced exactly when the coalitions of weight $1$ form a partition of $N$. Consequently a game is cohesive (OR 258.1) exactly when $\sum_S \lambda_S v(S) \le v(N)$ for every $0/1$ balanced collection.

ATLAS's `MathlibExt.GameTheory.ApproximateCore.isBalancedWeights_iff_of_zero_or_one` proves the first sentence: $0/1$ weights are balanced exactly when the coalitions of weight $1$ are the parts of a partition of the agent set. `MathlibExt.GameTheory.ApproximateCore.isIntegralBalancedWeights_iff_exists_finpartition` says the same for `MathlibExt.GameTheory.ApproximateCore.IsIntegralBalancedWeights`: such weights are the indicator of the parts of a partition (**ATLAS**; [IntegralBalancedWeights.lean](../../../MathlibExt/GameTheory/IntegralBalancedWeights.lean)); `isBalancedWeights_indicator` is the direction from partitions. The second sentence is `MathlibExt.GameTheory.ShapleyValue.isCohesive_iff_forall_isIntegralBalancedWeights`: a game is `IsCohesive` exactly when $\sum_S w(S)\, v(S) \le v(N)$ for every `IsIntegralBalancedWeights w` (**ATLAS**; [CohesiveBalancedWeights.lean](../../../MathlibExt/GameTheory/CohesiveBalancedWeights.lean)). With Theorem 9.1 it shows that every balanced game is cohesive.

**8.5 Partitions are not enough.** In the majority game $[2; 1, 1, 1]$ (OR Example 260.3 with $n = 3$) every partition passes, so the game is cohesive, but the three pairs with weight $1/2$ each earn $3/2 > 1 = v(N)$. The checked examples `fractionalWeights` (balanced, not integral) and `singletonWeights` (integral) in [ApproximateCore.lean](../../../MathlibExtTest/GameTheory/ApproximateCore.lean) separate the two notions.

## Exercises

1. **(a)** For $n = 3$, check that $\lambda_{\{i\}} = 1$ for each $i$ and $\lambda_S = 1/2$ for each pair are balanced collections (OR p. 262).
2. **(a)** For $[2; 1, 1, 1]$ evaluate $\sum_S \lambda_S v(S)$ for both collections of Exercise 1, and check every partition.
3. **(b)** OR Exercise 263.2: $N = \{1, 2, 3, 4\}$, $v(N) = 1$, $v(S) = 3/4$ for $S \in \{\{1,2\}, \{1,3\}, \{1,4\}, \{2,3,4\}\}$, and $v(S) = 0$ otherwise. Find a balanced collection supported on those four coalitions and conclude that the core is empty.
4. **(b)** Show that $\lambda_{\{1,2\}} = \lambda_{\{1\}} = 1$, all others $0$, is not balanced for $n = 2$, and say which coverage equation fails.
5. **(c)** Prove Lemma 8.2 and Theorem 8.3.
6. **(c)** Prove Proposition 8.4.

## Solutions

1. Singletons: each player lies in exactly one singleton, weight $1$. Pairs: each player lies in exactly two pairs, $1/2 + 1/2 = 1$.
2. Singletons: $0$. Pairs: $3 \cdot \tfrac12 \cdot 1 = \tfrac32 > 1$. The partitions are $\{N\}$ (sum $1$), $\{\text{pair}, \text{singleton}\}$ (sum $1$) and three singletons (sum $0$), all at most $1$.
3. Coverage: player 1 gives $\lambda_{12} + \lambda_{13} + \lambda_{14} = 1$; players 2, 3, 4 give $\lambda_{1j} + \lambda_{234} = 1$. So $\lambda_{12} = \lambda_{13} = \lambda_{14} = 1 - \lambda_{234}$ and $3(1 - \lambda_{234}) = 1$: $\lambda_{234} = 2/3$, the others $1/3$. Then $\sum \lambda_S v(S) = \tfrac34(3 \cdot \tfrac13 + \tfrac23) = \tfrac54 > 1$, so the game is not balanced and by Theorem 8.3 its core is empty.
4. Player 1 lies in both coalitions, total $2 \ne 1$. Player 2 lies only in $\{1,2\}$, total $1$.
5. Lemma 8.2: $S$ contains some $i$, and $\lambda_S \le \sum_{T \ni i} \lambda_T = 1$ since the other terms are nonnegative. Theorem 8.3: $\sum_S \lambda_S v(S) \le \sum_S \lambda_S x(S) = \sum_S \lambda_S \sum_{i \in S} x_i = \sum_i x_i \sum_{S \ni i} \lambda_S = \sum_i x_i = x(N)$, using $\lambda_S \ge 0$ in the first step and exchanging the finite sums in the third. For a core element $x(N) = v(N)$.
6. With $0/1$ weights, $\sum_{S \ni i} \lambda_S = 1$ says that exactly one coalition of weight $1$ contains $i$: the weight-$1$ coalitions are nonempty, pairwise disjoint (a common member would be covered twice) and cover $N$. Conversely a partition covers each player once. Cohesiveness is the balancedness inequality restricted to these collections.

## Checked in Lean

- Exercises 1–2 and 8.5: [WeightedVotingExamples.lean](../../../MathlibExt/GameTheory/WeightedVotingExamples.lean) proves `isBalancedWeights_halfPairWeights` and `sum_halfPairWeights_mul_majorityGame` (the half-pair cover has weighted worth $3/2$ in $[2; 1, 1, 1]$), and its test file [WeightedVotingExamples.lean](../../../MathlibExtTest/GameTheory/WeightedVotingExamples.lean) checks that weight $1$ on every pair is not balanced.
- Theorem 8.3 for a feasible but not budget-balanced point: [CoreDualCertificate.lean](../../../MathlibExtTest/GameTheory/CoreDualCertificate.lean).
- Balanced versus integral weights: `fractionalWeights` and `singletonWeights` in [ApproximateCore.lean](../../../MathlibExtTest/GameTheory/ApproximateCore.lean).
- Lemma 8.2, Proposition 8.4 and Exercise 4: [IntegralBalancedWeights.lean](../../../MathlibExtTest/GameTheory/IntegralBalancedWeights.lean) checks that balanced weights give a pair weight at most $1$, that the bound fails at the empty coalition without the zero empty weight, that weight $1$ on $\{1, 2\}$ and on $\{1\}$ is not balanced (Exercise 4), that the singleton partition and the grand coalition give integral balanced weights, that two overlapping coalitions cannot both have weight $1$, and that with no agents the only integral balanced weights are zero.
- The second sentence of Proposition 8.4: [CohesiveBalancedWeights.lean](../../../MathlibExtTest/GameTheory/CohesiveBalancedWeights.lean) checks both directions on a general game, that every balanced game is cohesive, that an additive game meets the inequality for every integral family, and that the two-player game with $v(\{1\}) = v(\{2\}) = 1 = v(N)$ violates it for an integral family.
- 8.5 and Exercise 2: [WeightedVotingVariants.lean](../../../MathlibExtTest/GameTheory/WeightedVotingVariants.lean) checks that no integral balanced collection exceeds $v(N)$ in $[2; 1, 1, 1]$, so no partition certifies its empty core. Fractional certificates do, and there is more than one: the half-pair weights give $3/2$, and weight $1/4$ on each pair with $1/2$ on $N$ is also balanced and gives $3 \cdot \frac14 + \frac12 = \frac54 > 1$.
- Exercises 3 and 6 have written proofs only.

## Boundary mistakes

- **Certifying a nonempty core with partitions.** $[2; 1, 1, 1]$ passes every partition and has an empty core.
- **Forgetting that $\lambda$ ranges over nonempty coalitions.** A weight on $\varnothing$ covers nobody; it is harmless only because $v(\varnothing) = 0$.
- **Using $\lambda$ with $\sum_{S \ni i} \lambda_S \le 1$.** Sub-covers are not balanced, and allowing them changes the theorem: with one player and $v(\{1\}) = -1$, the all-zero sub-cover earns $0 > -1 = v(N)$, yet $x_1 = -1$ is in the core.
- **Reading weak duality as the whole theorem.** Theorem 8.3 is the easy direction; the converse needs separation or LP duality (Week 9).
