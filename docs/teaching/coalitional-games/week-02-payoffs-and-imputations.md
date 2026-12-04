# Week 2. Payoffs, exact feasibility, free disposal and imputations

A payoff profile can fail in two different ways: it can promise more than the grand coalition has, or less. Osborne and Rubinstein's feasibility rules out both; free disposal rules out only the first. This week separates the two, and shows when the inequalities a coalition can enforce make the difference disappear.

**Objectives.** After this week you can distinguish exact feasibility from free disposal, decide whether a game has imputations and describe them, and prove that coalition lower bounds force a disposal-feasible profile to be efficient and individually rational.

**Uses.** Additive games (1.4).

**Sources.** OR p. 258, the paragraph before Definition 258.2 ($S$-feasible payoff vectors and feasible payoff profiles); OR §14.2, p. 278 (imputations). The disposal-feasible sets are the transferable-utility case in L. S. Shapley, "On Balanced Games Without Side Payments," in *Mathematical Programming*, Academic Press (1973), pp. 261–290, §2, as cited in [NontransferableUtility.lean](../../../MathlibExt/GameTheory/NontransferableUtility.lean).

## Lesson

**2.1 Payoff profiles.** A *payoff profile* is $x \in \mathbb{R}^N$; write $x(S) = \sum_{i \in S} x_i$.

**2.2 Definition (OR p. 258).** A vector $(y_i)_{i \in S}$ is *$S$-feasible* if $y(S) = v(S)$. A *feasible payoff profile* is an $N$-feasible one: $x(N) = v(N)$. Feasibility in OR is an **exact division**.

**2.3 Free disposal.** Call $x$ *disposal-feasible* for $S$ if $x(S) \le v(S)$: the coalition may throw part of its worth away. ATLAS's transferable-utility embedding `MathlibExt.GameTheory.ShapleyValue.CoopGame.toNTUGame` uses this notion, and `MathlibExt.GameTheory.ShapleyValue.CoopGame.mem_feasible_toNTUGame` states that $x$ is feasible for a finite coalition $S$ exactly when $\sum_{i \in S} x_i \le v(S)$ (**ATLAS**). In particular every vector is feasible for $\varnothing$.

**2.4 Definition (OR p. 278).** An *imputation* is a feasible payoff profile with $x_i \ge v(\{i\})$ for every $i$ (individual rationality). ATLAS's `MathlibExt.GameTheory.Nucleolus.preimputations` is the set of $x$ with $\sum_i x_i = v(N)$, and `MathlibExt.GameTheory.Nucleolus.imputations` adds $v(\{i\}) \le x_i$ for every $i$ (**ATLAS**).

> **Proposition 2.5 (ATLAS; course proof).** The set of imputations is nonempty if and only if $\sum_{i \in N} v(\{i\}) \le v(N)$. When $N \ne \varnothing$ and the *surplus* $\sigma = v(N) - \sum_i v(\{i\})$ is positive, it is the set $\{v(\{i\}) + \sigma t_i\}$ with $t \ge 0$, $\sum_i t_i = 1$; when $\sigma = 0$ it is the single profile $x_i = v(\{i\})$.

In ATLAS: `MathlibExt.GameTheory.Nucleolus.imputations_nonempty_iff` (nonempty iff $\sum_i v(\{i\}) \le v(N)$, the empty player set included), `MathlibExt.GameTheory.Nucleolus.imputations_eq_image_of_pos` (the simplex parametrization when $\sigma > 0$; no hypothesis $N \ne \varnothing$ is needed, since $\sigma > 0$ forces it) and `MathlibExt.GameTheory.Nucleolus.imputations_eq_singleton` (the single imputation when $\sigma = 0$) (**ATLAS**; [ImputationsAndCore.lean](../../../MathlibExt/GameTheory/ImputationsAndCore.lean)).

> **Proposition 2.6 (ATLAS; course proof).** Call $x$ *coalitionally rational* if $x(S) \ge v(S)$ for every nonempty $S$. If $x$ is coalitionally rational, then $x$ is feasible if and only if it is disposal-feasible for $N$.

This is the content of `MathlibExt.GameTheory.BondarevaShapleyWanted.isCoreAllocation_iff_sum_le` (**ATLAS**): an allocation satisfies $\sum_i x_i = v(N)$ and $v(S) \le x(S)$ for all $S$ exactly when $\sum_i x_i \le v(N)$ and $v(S) \le x(S)$ for all nonempty $S$. The grand coalition's own lower bound supplies the reverse inequality; with no players both sides are $0$.

> **Proposition 2.7 (ATLAS; course proof).** A feasible, coalitionally rational payoff profile is an imputation.

The proof uses only the singleton coalitions. In ATLAS it is `MathlibExt.GameTheory.BondarevaShapleyWanted.IsCoreAllocation.mem_imputations`: an allocation satisfying `IsCoreAllocation v x` lies in `imputations v` ([ExactCoalitionBlocking.lean](../../../MathlibExt/GameTheory/ExactCoalitionBlocking.lean)) (**ATLAS**). Week 3 shows that the feasible, coalitionally rational profiles are exactly the core, so Proposition 2.7 says the core lies inside the imputations.

**Empty player set.** If $N = \varnothing$ there is exactly one payoff profile, the empty one. Its total is $0 = v(\varnothing) = v(N)$, so it is feasible, an imputation and coalitionally rational. The checked examples in [ExactCoalitionBlocking.lean](../../../MathlibExtTest/GameTheory/ExactCoalitionBlocking.lean) (every profile of a game with no players is an imputation, by way of the core) and [ImputationsAndCore.lean](../../../MathlibExtTest/GameTheory/ImputationsAndCore.lean) (every game with no players has an imputation) include this case.

## Exercises

1. **(a)** For the game of Week 1, Exercise 1 ($v(\{1\}) = 3$, $v(\{2\}) = -1$, $v(N) = 2$), find all imputations.
2. **(a)** Start from the additive game with $a = (4, -2, 1)$ and raise $v(N)$ from $3$ to $5$, keeping every other worth. Compute the surplus and the equal-surplus imputation.
3. **(b)** In the game of Exercise 2, show that $(3, 1, 1)$ is feasible but not an imputation, and list every nonempty coalition $S$ with $v(S) > x(S)$. Then show that $(4, -2, 1)$ is individually rational and disposal-feasible for $N$ but not feasible, and that $N$ is the only coalition with $v(S) > x(S)$.
4. **(b)** Show that in an additive game the unique imputation is $x = a$.
5. **(c)** Prove Proposition 2.5.
6. **(c)** Prove Propositions 2.6 and 2.7.

## Solutions

1. Imputations satisfy $x_1 + x_2 = 2$, $x_1 \ge 3$, $x_2 \ge -1$. Adding the two inequalities gives $x_1 + x_2 \ge 2$ with equality only if both are tight, so $x = (3, -1)$ is the only imputation. The surplus is $0$.
2. $\sigma = 5 - (4 - 2 + 1) = 2$. The equal-surplus imputation is $(4 + 2/3, -2 + 2/3, 1 + 2/3) = (14/3, -4/3, 5/3)$, with total $15/3 = 5$. It is also coalitionally rational: $x(\{1,2\}) = 10/3 \ge 2$, $x(\{1,3\}) = 19/3 \ge 5$, $x(\{2,3\}) = 1/3 \ge -1$.
3. $(3, 1, 1)$ sums to $5$, so it is feasible, but $x_1 = 3 < 4 = v(\{1\})$. The coalitions with $v(S) > x(S)$ are $\{1\}$ ($4 > 3$) and $\{1, 3\}$ ($5 > 4$). For $(4, -2, 1)$: each $x_i = v(\{i\})$, the total is $3 \le 5$, and every coalition other than $N$ has $x(S) = v(S)$; only $N$ has $v(N) = 5 > 3$. Under OR's exact feasibility $(4, -2, 1)$ is not even a candidate; under free disposal it is a candidate that the grand coalition itself rejects. `MathlibExt.GameTheory.ShapleyValue.CoopGame.blocks_toNTUGame_iff` (Week 3) makes exactly this rejection: $N$ blocks $x$ in the embedding because $\sum_i x_i < v(N)$.
4. In an additive game $\sum_i v(\{i\}) = \sum_i a_i = v(N)$, so $\sigma = 0$ and Proposition 2.5 gives the single imputation $x_i = a_i$.
5. If $x$ is an imputation, summing $x_i \ge v(\{i\})$ gives $v(N) = x(N) \ge \sum_i v(\{i\})$. Conversely suppose $\sigma \ge 0$. If $N = \varnothing$, the empty profile is the imputation. Otherwise every $x$ with $x_i \ge v(\{i\})$ and $x(N) = v(N)$ can be written $x_i = v(\{i\}) + d_i$ with $d_i \ge 0$ and $\sum d_i = \sigma$. If $\sigma > 0$, put $t_i = d_i / \sigma$; if $\sigma = 0$, every $d_i = 0$. Each such $x$ is an imputation, and $t = (1/n, \dots, 1/n)$ shows the set is nonempty.
6. Proposition 2.6: a feasible profile is disposal-feasible for $N$. Conversely, if $x(N) \le v(N)$ and $N \ne \varnothing$, coalitional rationality for $S = N$ gives $x(N) \ge v(N)$, so $x(N) = v(N)$; if $N = \varnothing$, $x(N) = 0 = v(N)$. Proposition 2.7: take $S = \{i\}$ in coalitional rationality to get $x_i \ge v(\{i\})$.

## Checked in Lean

- [ExactCoalitionBlocking.lean](../../../MathlibExtTest/GameTheory/ExactCoalitionBlocking.lean) uses the game of Exercise 1 (`projects`). It checks that the signed split $(3, -1)$ is a core allocation, that every core allocation of the game is an imputation (Proposition 2.7), that $(0, 2)$ is efficient (a preimputation) yet blocked by $\{1\}$, that paying nothing is disposal-feasible for the grand coalition but not an exact division (Exercise 3's distinction), and that on an empty player type every profile is an imputation.
- Proposition 2.6 is `MathlibExt.GameTheory.BondarevaShapleyWanted.isCoreAllocation_iff_sum_le` in [BondarevaShapley.lean](../../../MathlibExt/GameTheory/BondarevaShapley.lean).
- [ImputationsAndCore.lean](../../../MathlibExtTest/GameTheory/ImputationsAndCore.lean) checks Exercise 1 (the single imputation $(3, -1)$), Exercise 2 (the equal-surplus imputation $(14/3, -4/3, 5/3)$ as the simplex point $t = (1/3, 1/3, 1/3)$), the first half of Exercise 3 ($(3, 1, 1)$ is feasible and not an imputation), a game whose standalone worths exceed $v(N)$ and so has no imputations, why the simplex form needs $\sigma > 0$, and the empty player set.
- Exercise 4 and the coalition list in Exercise 3 have written solutions only.

## Boundary mistakes

- **Treating "feasible" as "$x(N) \le v(N)$".** In OR it is an equality. With free disposal a profile can be feasible and wasteful, and then $N$ itself objects (Exercise 3).
- **Forgetting that the grand coalition is a coalition.** Proposition 2.6 works because $S = N$ is among the constraints; drop it and $x = (0, \dots, 0)$ satisfies every constraint of a game with negative worths.
- **Assuming imputations exist.** They exist only when the singleton worths do not exceed $v(N)$ (Proposition 2.5); cohesive games (OR 258.1) always satisfy this, which ATLAS records as `MathlibExt.GameTheory.ShapleyValue.IsCohesive.sum_charFun_singleton_le`; other games need not.
- **Assuming a value is an imputation.** OR's values are feasible by definition (p. 290) but need not be individually rational (Week 6, Exercise 5).
