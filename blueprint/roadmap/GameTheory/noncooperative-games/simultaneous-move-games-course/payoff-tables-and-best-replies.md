# Week 1: Payoff tables and best replies

A strategic game lists, for every combination of actions, what each player gets. This unit reads such tables, converts between utilities and costs, finds best replies, and defines a pure Nash equilibrium as a profile of mutual best replies.

## Learning objectives

After this unit you can:

1. read a finite strategic game as players, nonempty action sets and one utility function per player defined on pure profiles;
2. translate between utilities and costs without confusing one player's cost with another player's utility;
3. compute each player's best replies to each opponent profile, and find all pure Nash equilibria;
4. check a candidate equilibrium against every unilateral deviation, and explain why a single player's payoff change can move the equilibria without changing the other player's best replies.

## Prerequisites

- Finite sets, functions, and maxima of finitely many real numbers.
- No earlier unit.

## Lesson

### Games, profiles, utilities and costs

A **finite strategic game** has a finite set $N$ of players; for each player $i$ a finite nonempty set $A_i$ of actions; and for each player a utility $u_i : \prod_{j \in N} A_j \to \mathbb{R}$. A **pure profile** $a = (a_j)_{j \in N}$ chooses one action per player. For a profile $a$ and an action $b \in A_i$, write $(b, a_{-i})$ for the profile that agrees with $a$ except that player $i$ plays $b$. This is a **unilateral deviation** of player $i$.

Some models describe costs instead: $c_i = -u_i$, and the player minimizes $c_i$. Minimizing $c_i$ and maximizing $u_i$ give the same choices. Note what this does *not* say: in general $c_1$ has nothing to do with $u_2$. Only in a zero-sum game (week 9) is one player's cost the other's utility.

### Best replies and pure Nash equilibrium

Action $b \in A_i$ is a **best reply** of player $i$ to the profile $a$ if $u_i(b, a_{-i}) \ge u_i(b', a_{-i})$ for every $b' \in A_i$. Best replies depend only on $a_{-i}$, and since $A_i$ is finite and nonempty, every opponent profile has at least one best reply.

A pure profile $a$ is a **pure Nash equilibrium** if every player's action is a best reply to $a$ (Osborne and Rubinstein, Definition 14.1). Equivalently, no unilateral deviation helps the deviator: $u_i(b, a_{-i}) \le u_i(a)$ for every player $i$ and every $b \in A_i$. The equivalence is immediate: "$a_i$ is a best reply" says exactly that $u_i(a) = u_i(a_i, a_{-i}) \ge u_i(b, a_{-i})$ for every $b$.

In cost form the same profile is an equilibrium when $c_i(a) \le c_i(b, a_{-i})$ for every $i$ and $b$: multiply each inequality by $-1$.

### Reading a two-player table

For two players we write the row player's action as the row and the column player's as the column; the cell holds (row utility, column utility). To find pure equilibria, mark in each column the row player's best entries and in each row the column player's best entries; the cells marked twice are the pure equilibria.

## Worked example: the prisoner's dilemma

Actions are C (cooperate) and D (defect) for both players.

| | C | D |
| --- | --- | --- |
| **C** | (3, 3) | (0, 4) |
| **D** | (4, 0) | (1, 1) |

Row's best replies: against C, D gives 4 and C gives 3, so D; against D, D gives 1 and C gives 0, so D. By symmetry the column player's best reply is always D. The only cell marked twice is (D, D), the unique pure Nash equilibrium. Every unilateral deviation from (D, D) gives the deviator 0 < 1. Yet (C, C) gives both players 3 > 1: the equilibrium is Pareto dominated.

## Exercises

**A1.** In the prisoner's dilemma, write the cost table $c_i = -u_i$ and find the pure equilibria in cost form.

**A2.** A player whose action set is a single action $\{x\}$ is part of a game. Show that this player's action is a best reply at every profile.

**B1.** In the prisoner's dilemma, change *only* the column player's utilities: she now gets 1 for playing C and 0 for playing D, whatever the row player does. Show that the row player's best replies are unchanged, and find the new pure equilibria.

**B2.** Check your answer to B1 against every unilateral deviation, not by the marking method.

**C1.** Prove that if one player's utility is changed and nothing else is, the other players' best-reply correspondences are unchanged. Use B1 to show that the set of pure equilibria can still change.

**C2.** Give a two-player game with no pure Nash equilibrium.

## Solutions

**A1.** The cost table has cells (−3, −3), (0, −4), (−4, 0), (−1, −1). Row minimizes: against C, D costs −4 < −3 = C; against D, D costs −1 < 0 = C. Symmetrically for the column player. The unique equilibrium is again (D, D), as it must be since minimizing $-u_i$ is maximizing $u_i$.

**A2.** The only comparison is $u_i(x, a_{-i}) \ge u_i(x, a_{-i})$, which holds. So in any profile that player never wants to deviate, and only the other players' conditions matter.

**B1.** The row player's utilities are untouched, so row's best replies are still D against C (4 > 3) and D against D (1 > 0). The column player now gets 1 from C and 0 from D against either row, so her best reply is always C. The row player always plays D and the column player always plays C: the unique pure equilibrium is (D, C), with payoffs (4, 1).

**B2.** At (D, C): row deviating to C gets 3 < 4; column deviating to D gets 0 < 1. Both deviations hurt, so (D, C) is an equilibrium. At (D, D): column deviating to C gets 1 > 0, so not an equilibrium. At (C, C): row deviating to D gets 4 > 3. At (C, D): row deviating to D gets 1 > 0. So (D, C) is the only one.

**C1.** Player $j$'s best replies to $a_{-j}$ are determined by the numbers $u_j(b, a_{-j})$ for $b \in A_j$, so changing $u_i$ with $i \ne j$ leaves them unchanged. But the equilibrium set is the intersection of all players' best-reply conditions, and player $i$'s own condition changed. In B1 the row player's best replies did not change, yet the equilibrium moved from (D, D) to (D, C).

**C2.** Matching pennies: actions H and T; the row player gets 1 if the actions match and −1 otherwise, the column player the opposite. At a matching cell the column player gains 2 by switching; at a mismatching cell the row player gains 2 by switching. No cell is an equilibrium (week 7 finds its mixed equilibrium).

## Sources

- Osborne and Rubinstein, *A Course in Game Theory* (1994), §§2.1–2.3: Definition 11.1 (strategic game) and Definition 14.1 (Nash equilibrium).
- Polak, Yale ECON 159 (2007), and Yildiz, MIT 14.12 (2012), for the role of the prisoner's dilemma at the start of the course.

## Library pointers

- [Expected payoff at a pure profile](../expected-payoff-single.md) (used again in week 5).
- [Cost view of a strategic game](../nash-s-theorem/normal-form-game-adapters/cost.md), [game built from costs](../nash-s-theorem/normal-form-game-adapters/of-cost.md), and [Nash equilibrium in the cost view](../nash-s-theorem/normal-form-game-adapters/is-nash-iff-is-pure-nash-cost.md).
- [Matching pennies has no pure Nash equilibrium](../nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md).
- Lean names: [`MathlibExt.GameTheory.StrategicGame`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/StrategicGame.lean#L48), [`MathlibExt.GameTheory.StrategicGame.IsBestResponse`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/StrategicGame.lean#L59), [`MathlibExt.GameTheory.StrategicGame.IsNash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/StrategicGame.lean#L65), [`MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/StrategicGame.lean#L79), `MathlibExt.GameTheory.StrategicGame.cost`, `MathlibExt.GameTheory.StrategicGame.ofCost`, `MathlibExt.GameTheory.StrategicGame.isNash_iff_isPureNash_cost`.

- [`pd_isNash_iff`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/PayoffTables.lean#L67), [`pdColumnChanged_isNash_DC`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/PayoffTables.lean#L115), [`singleton_isNash`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/PayoffTables.lean#L130).
