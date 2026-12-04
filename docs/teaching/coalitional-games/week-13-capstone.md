# Week 13. Capstone: acceptance is a second calculation

Computing an allocation is the first calculation. The second is checking it against every coalition, and that is the one that decides whether the allocation will be accepted. This capstone runs both calculations on two three-player committees. Work it as a take-home problem set; every answer is a number or a short proof.

**Objectives.** After this week you can carry a weighted voting game from its worth table through pivots, the Shapley value, the core and a balanced certificate, and check a proposed allocation against every coalition before calling it acceptable.

**Uses.** The core as an inequality system (3.3), the subset formula (5.3), weak duality (8.3), the pivot formula (12.5) and the veto core (12.8).

**Sources.** The problems are original. Cross-checks: the first committee is OR Example 294.3 (p. 294) under other names, with OR's Shapley value and core; the second is OR Example 260.3 (p. 260) for $n = 3$; OR Exercise 261.1 (p. 261) for veto players; AGT §15.2.1 (p. 389) for half-pair certificates and §15.6.1 (p. 403) for orders.

## Committee 1: $[3; 2, 1, 1]$

Players $A$, $B$, $C$ have $2$, $1$, $1$ votes; a coalition wins with at least $3$.

1. **(a)** Write the worth of every coalition, including $\varnothing$. Which two-player coalition loses?
2. **(a)** List the six orders $ABC, ACB, BAC, BCA, CAB, CBA$ and the pivot of each. Compute $\varphi$.
3. **(a)** Recompute $\varphi$ with the subset formula and with the dividends.
4. **(b)** Prove that $x$ is a core allocation if and only if $x = (1, 0, 0)$.
5. **(b)** Name every winning coalition that rejects $\varphi$, with the size of its gap.
6. **(c)** Raise $A$'s weight to $3$. Recompute the worths, $\varphi$ and the core, and explain what changed.

## Committee 2: $[2; 1, 1, 1]$

Each player has one vote; a coalition wins with at least $2$.

7. **(a)** Write every worth and compute $\varphi$.
8. **(b)** Show that the weights $\lambda_{AB} = \lambda_{AC} = \lambda_{BC} = 1/2$ are balanced, compute $\sum_S \lambda_S v(S)$, and conclude that the core is empty. Show that no partition of $\{A, B, C\}$ certifies this.
9. **(c)** Without using balanced weights, prove the core is empty directly from three coalition constraints, and explain why that argument is Theorem 8.3 in disguise.

## Solutions

1. $v(\varnothing) = 0$; $v(\{A\}) = 0$ (weight $2$), $v(\{B\}) = v(\{C\}) = 0$; $v(\{A, B\}) = v(\{A, C\}) = 1$ (weight $3$); $v(\{B, C\}) = 0$ (weight $2 < 3$); $v(N) = 1$. $\{B, C\}$ loses.
2. $ABC$: $A$ brings weight $2$, $B$ makes $3$: pivot $B$. $ACB$: pivot $C$. $BAC$: $B$ has $1$, $A$ makes $3$: pivot $A$. $BCA$: $B, C$ have $2$, $A$ makes $4$: pivot $A$. $CAB$: pivot $A$. $CBA$: pivot $A$. So $A$ pivots in $4$ orders, $B$ and $C$ in one each, and by Theorem 12.5 $\varphi = (4/6, 1/6, 1/6) = (2/3, 1/6, 1/6)$. $B$'s whole value comes from the single order $ABC$.
3. Subset formula for $B$: the coalitions $T \ni B$ are $\{B\}$, $\{A, B\}$, $\{B, C\}$ and $N$, with marginals $v(T) - v(T \setminus \{B\})$ equal to $0$, $1$, $0$ and $v(N) - v(\{A, C\}) = 0$. Only $\{A, B\}$ contributes, with weight $1!\,1!/3! = 1/6$, so $\varphi_B = 1/6$; likewise $\varphi_C = 1/6$, and efficiency gives $\varphi_A = 2/3$. Dividends: $\alpha_{AB} = \alpha_{AC} = 1$, $\alpha_N = 1 - 1 - 1 - 0 = -1$, all others $0$; $\varphi_A = \tfrac12 + \tfrac12 - \tfrac13 = \tfrac23$, $\varphi_B = \tfrac12 - \tfrac13 = \tfrac16$.
4. Core constraints: $x_A, x_B, x_C \ge 0$, $x_A + x_B \ge 1$, $x_A + x_C \ge 1$, $x_B + x_C \ge 0$, $x_A + x_B + x_C = 1$. From $x_A + x_B \ge 1$ and the total, $x_C \le 0$, so $x_C = 0$; likewise $x_B = 0$, and then $x_A = 1$. Conversely $(1, 0, 0)$ meets every constraint: each winning coalition contains $A$ and gets $1$. This is Theorem 12.8(b) with $V = \{A\}$.
5. $x(\{A, B\}) = 2/3 + 1/6 = 5/6 < 1$ and $x(\{A, C\}) = 5/6 < 1$: both reject $\varphi$ with gap $1/6$. Theorem 3.2's witness for $\{A, B\}$ is $(2/3 + 1/12, 1/6 + 1/12) = (3/4, 1/4)$, an exact division of $1$ that improves both members. $N$ and $\{B, C\}$ do not reject it.
6. With weights $(3, 1, 1)$ and quota $3$, $A$ alone wins and $B$, $C$ are null: $v(S) = [A \in S]$. Every order makes $A$ pivotal, $\varphi = (1, 0, 0)$, and the core is $\{(1, 0, 0)\}$. One more vote turned $A$ from a veto player into a dictator, and $B$ and $C$ lost the $1/6$ they had from orders in which they completed a majority.
7. $v = 0$ on $\varnothing$ and singletons, $1$ on each pair and on $N$. All three players are interchangeable, so $\varphi = (1/3, 1/3, 1/3)$.
8. Each player lies in two pairs, $1/2 + 1/2 = 1$, so the weights are balanced; $\sum \lambda_S v(S) = 3/2 > 1 = v(N)$. By Theorem 8.3 (or Corollary 9.3) the core is empty. Partitions: $\{N\}$ gives $1$; a pair and a singleton give $1$; three singletons give $0$. None exceeds $v(N)$.
9. A core allocation would satisfy $x_A + x_B \ge 1$, $x_A + x_C \ge 1$, $x_B + x_C \ge 1$; adding them gives $2(x_A + x_B + x_C) \ge 3$, contradicting $x(N) = 1$. Adding the three constraints and dividing by $2$ is exactly multiplying each by $\lambda_S = 1/2$ and summing, the interchange of sums in Theorem 8.3.

## Mistakes that fail a check

Each claim below is false, and the check it fails is named.

- **"$\varphi = (2/3, 1/6, 1/6)$ is a core allocation."** It fails the coalition bound for $S = \{A, B\}$ in `MathlibExt.GameTheory.BondarevaShapleyWanted.isCoreAllocation_iff_sum_le`: $v(\{A, B\}) = 1 > 5/6$.
- **"The core of Committee 1 is empty, since the fair allocation is rejected."** $(1, 0, 0)$ satisfies every constraint (Solution 4).
- **"$B$ and $C$ have one vote each and $A$ two, so power is $(1/2, 1/4, 1/4)$."** Pivot counting gives $(2/3, 1/6, 1/6)$; a vote share is not power (Week 12).
- **"Committee 2 is cohesive, so its core is nonempty."** Cohesiveness checks partitions only; the half-pair weights violate balancedness, and Theorem 9.1 (`bondareva_shapley`) needs every balanced collection.
- **"$\{B, C\}$ rejects $\varphi$ in Committee 1."** It is losing: $v(\{B, C\}) = 0 \le 1/3$.
- **"A blocking coalition only needs to match its payoff."** Equality never blocks (Theorem 3.2); $N$ with $x(N) = v(N)$ does not reject anything.

## Checked in Lean

The declarations below, in [WeightedVotingExamples.lean](../../../MathlibExt/GameTheory/WeightedVotingExamples.lean), prove exactly the claims named in each row; there $A, B, C$ are `0, 1, 2`, `vetoGame` is `weightedGame ![2, 1, 1] 3` and `majorityGame` is `weightedGame ![1, 1, 1] 2`.

| Solution | Claim | Declarations in `MathlibExt.GameTheory.WeightedVotingExamples` |
| --- | --- | --- |
| 1 | the worth of every coalition: $v(S) = 1$ exactly when $A$ belongs to $S$ and at least one of $B$ and $C$ belongs to $S$, so $\{B, C\}$ loses and $\{A, B\}$, $\{A, C\}$ win | `vetoGame_charFun` |
| 2 | in every order, $A$ is the pivot unless it arrives first, and then the second arrival is; $\varphi = (2/3, 1/6, 1/6)$ | `isPivotal_vetoGame_iff`, `shapleyFormula_vetoGame` |
| 4 | $A$ is the only veto player; the core is $\{(1, 0, 0)\}$ | `isVeto_vetoGame_iff`, `isCoreAllocation_vetoGame_iff` |
| 5 | $\{A, B\}$ and $\{A, C\}$ reject $\varphi$, which is not a core allocation | `shapleyFormula_vetoGame_rejected_AB`, `shapleyFormula_vetoGame_rejected_AC`, `not_isCoreAllocation_shapleyFormula_vetoGame` |
| 7 | the worths of $[2; 1, 1, 1]$ ($v(S) = 1$ exactly when $|S| \ge 2$), the pivot of every order (the second arrival), and $\varphi = (1/3, 1/3, 1/3)$ | `majorityGame_charFun`, `isPivotal_majorityGame_iff`, `shapleyFormula_majorityGame` |
| 8 | the half-pair weights are balanced with weighted worth $3/2$; the game is not balanced; the core is empty | `isBalancedWeights_halfPairWeights`, `sum_halfPairWeights_mul_majorityGame`, `not_isBalanced_majorityGame`, `not_exists_isCoreAllocation_majorityGame` |

Solution 3's dividends are checked for OR's worth table of the same game as `market_mobiusCoeff` in [ShapleyValueAxioms.lean](../../../MathlibExtTest/GameTheory/ShapleyValueAxioms.lean); its subset-formula computation is written only. The six-order table of Solution 2 itself, with the pivots $B, C, A, A, A, A$, the check that the six listed orders are all the orders of three players, and the worths of the pairs are checked examples in the test file [WeightedVotingExamples.lean](../../../MathlibExtTest/GameTheory/WeightedVotingExamples.lean), each pivot derived from `isPivotal_vetoGame_iff`; building that test module, as below, checks all six rows. The same test file checks four of the mistakes above: $A$'s power is not its vote share $2/4$, $\{B, C\}$ does not win, the equal split is not a core allocation of either committee, and weight $1$ on every pair is not balanced. Solution 6 is in [WeightedVotingVariants.lean](../../../MathlibExt/GameTheory/WeightedVotingVariants.lean): for $[3; 3, 1, 1]$, `MathlibExt.GameTheory.WeightedVotingVariants.dictatorGame_charFun` ($v(S) = 1$ exactly when $A \in S$), `MathlibExt.GameTheory.WeightedVotingVariants.isNullPlayer_dictatorGame` ($B$ and $C$ are null), `MathlibExt.GameTheory.WeightedVotingVariants.shapleyFormula_dictatorGame` ($\varphi = (1, 0, 0)$) and `MathlibExt.GameTheory.WeightedVotingVariants.isCoreAllocation_dictatorGame_iff` (the core is $\{(1, 0, 0)\}$). The test file [WeightedVotingVariants.lean](../../../MathlibExtTest/GameTheory/WeightedVotingVariants.lean) checks three more steps: the exact division $(3/4, 1/4)$ by which $\{A, B\}$ improves on $\varphi$ (Solution 5), the empty core of Committee 2 from the three pair constraints alone (Solution 9), and that no partition of the players, that is no integral balanced collection, exceeds $v(N)$ in Committee 2 (Solution 8's partition check). It also compares Committee 1 with Solution 6's $[3; 3, 1, 1]$, whose Shapley value lies in the same one-point core.

**Running the checks yourself.** From the root of the repository, build the module and its test file, [MathlibExtTest/GameTheory/WeightedVotingExamples.lean](../../../MathlibExtTest/GameTheory/WeightedVotingExamples.lean), which contains the six-order table:

```sh
lake build MathlibExt.GameTheory.WeightedVotingExamples MathlibExtTest.GameTheory.WeightedVotingExamples
```

A minimal file of your own that restates the three main conclusions and compiles only if they hold:

```lean
import MathlibExt.GameTheory.WeightedVotingExamples

open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.WeightedVotingExamples

example : shapleyFormula vetoGame = ![2 / 3, 1 / 6, 1 / 6] := shapleyFormula_vetoGame
example (x : Fin 3 → ℝ) : IsCoreAllocation vetoGame x ↔ x = ![1, 0, 0] :=
  isCoreAllocation_vetoGame_iff x
example : ¬ ∃ x, IsCoreAllocation majorityGame x := not_exists_isCoreAllocation_majorityGame
```

Check it with `lake env lean` followed by the file's path, run from the repository root.
