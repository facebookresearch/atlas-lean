# Week 12. Voting and pivotality

A committee member with more votes does not always have more power, and a member with votes can have none. In a weighted voting game the Shapley value counts the orders in which a member's arrival turns a losing coalition into a winning one; that count, not the vote count, measures power. This week proves the pivot formula, characterizes zero power, and finds the core of every simple game.

**Objectives.** After this week you can compute Shapley–Shubik power by counting pivots, prove that power is positive exactly when a swing coalition exists, characterize the core of any simple game by its veto players, and show by example that votes and power differ.

**Uses.** The subset formula (5.3), dummies and null players (6.2), and the core as an inequality system (3.3).

**Sources.** OR Exercise 261.1, p. 261 (simple games, veto players and the core); OR Exercise 289.2, p. 289 (weighted majority games); OR Examples 294.1 and 295.3, pp. 294–295; MM §2, pp. 305–306 (weighted majority games, pivots and the raw Shapley–Shubik index); SS (the original power index).

## Lesson

**12.1 Simple games (OR Exercise 261.1).** A game is *simple* if $v(S) \in \{0, 1\}$ for every $S$ and $v(N) = 1$. Coalitions of worth $1$ are *winning*. A *veto player* belongs to every winning coalition. OR does not require a simple game to be monotone: on $\{1, 2, 3\}$, $v(\{1\}) = 1$, $v(\{1, 2\}) = 0$, $v(N) = 1$ is simple. ATLAS's `MathlibExt.GameTheory.SimpleGame.IsSimple` follows OR: every worth is $0$ or $1$ (`IsZeroOne`) and $v(N) = 1$, with no monotonicity; `IsWinning` and `IsVeto` are as above (**ATLAS**; [SimpleGame.lean](../../../MathlibExt/GameTheory/SimpleGame.lean)).

**12.2 Weighted voting games.** Let $w_i \ge 0$ be integers and $q$ an integer with $0 < q \le w(N)$. The game $[q; w]$ has $v(S) = 1$ if $w(S) \ge q$ and $0$ otherwise. This is OR's weighted majority game (Exercise 289.2: $q \in \mathbb{R}$, $w \in \mathbb{R}^N_+$, within OR's simple games) with the two conditions that make it a normalized simple game: $q > 0$ gives $v(\varnothing) = 0$, and $q \le w(N)$ gives $v(N) = 1$. MM's weighted majority games further require $q > w(N)/2$. ATLAS's `MathlibExt.GameTheory.WeightedVoting.weightedGame w q hq` takes natural-number weights `w` and a quota `q` with a proof `hq : 0 < q`; it is simple exactly when $q \le w(N)$ (**ATLAS**; [WeightedVoting.lean](../../../MathlibExt/GameTheory/WeightedVoting.lean)).

> **Proposition 12.3 (ATLAS; course proof).** $[q; w]$ is a monotone simple game.

> **Proposition 12.4 (ATLAS; course proof).** In $[q; w]$, $\Delta_i(S) \in \{0, 1\}$, and $\Delta_i(S) = 1$ exactly when $S$ loses and $S \cup \{i\}$ wins. Call $i$ *pivotal* in an order $\pi$ if $\Delta_i(P_i(\pi)) = 1$, and call $S \not\ni i$ a *swing* for $i$ if $q - w_i \le w(S) < q$.

> **Theorem 12.5 (ATLAS; course proof).** $\varphi_i([q; w]) = \#\{\pi : i \text{ is pivotal in } \pi\}/n!$. Each order has exactly one pivotal player.

This is the *Shapley–Shubik index*; MM call the count the raw Shapley–Shubik index and divide by $n!$.

In ATLAS: Proposition 12.3 is `isZeroOne_weightedGame`, `monotone_weightedGame` and `isSimple_weightedGame_iff`; Proposition 12.4 is `MathlibExt.GameTheory.SimpleGame.IsPivotal` ($v(S) = 0$ and $v(S \cup \{i\}) = 1$) with `marginal_weightedGame` and `isPivotal_weightedGame_coe_iff_of_notMem` (the swing inequality); the first sentence of Theorem 12.5 is `MathlibExt.GameTheory.WeightedVoting.shapleyFormula_weightedGame`, and `MathlibExt.GameTheory.SimpleGame.shapleyFormula_eq_card_pivotalOrders_div` states it for every monotone zero-one game (**ATLAS**). The second sentence is `MathlibExt.GameTheory.SimpleGame.existsUnique_isPivotal_predecessors` for every monotone simple game, `MathlibExt.GameTheory.WeightedVoting.existsUnique_isPivotal_weightedGame` for $[q; w]$ with $q \le w(N)$, and `MathlibExt.GameTheory.WeightedVoting.existsUnique_quota_crossing` in the voters' arithmetic; summing over players, `MathlibExt.GameTheory.SimpleGame.sum_card_pivotalOrders` says the pivot counts add up to $n!$ (**ATLAS**; [UniquePivot.lean](../../../MathlibExt/GameTheory/UniquePivot.lean)). Existence alone, `exists_isPivotal_predecessors`, holds for every simple game; uniqueness needs monotonicity.

> **Theorem 12.6 (ATLAS; course proof).** The following are equivalent: (i) $\varphi_i > 0$; (ii) some order makes $i$ pivotal; (iii) $i$ has a swing.

> **Proposition 12.7 (ATLAS; course proof).** A player with $w_i = 0$ is null, so has power $0$. A player with $w_i > 0$ can also have power $0$, even when the quota is reachable, $q \le w(N)$.

> **Theorem 12.8 (OR Exercise 261.1; ATLAS; course proof).** Let $v$ be a simple game (not necessarily monotone) and $V$ its set of veto players. (a) If $V = \varnothing$ the core is empty. (b) If $V \ne \varnothing$ the core is $\{x \ge 0 : x(N) = 1,\ x_i = 0 \text{ for } i \notin V\}$.

Theorem 12.6 is `MathlibExt.GameTheory.WeightedVoting.shapleyFormula_weightedGame_pos_iff` (some order) and `shapleyFormula_weightedGame_pos_iff_exists_coalition` (some swing), with general forms `MathlibExt.GameTheory.SimpleGame.shapleyFormula_pos_iff` and `shapleyFormula_pos_iff_exists_coalition` for monotone zero-one games. Proposition 12.7's first sentence is `isNullPlayer_weightedGame` and `shapleyFormula_weightedGame_eq_zero`; its second, with the reachable quota, is `MathlibExt.GameTheory.WeightedVotingVariants.exists_pos_weight_shapleyFormula_eq_zero`, witnessed by $[4; 2, 2, 1]$. Theorem 12.8 is `MathlibExt.GameTheory.SimpleGame.isCoreAllocation_iff_veto`, with `exists_isCoreAllocation_iff` (the core is nonempty exactly when there is a veto player), and `isVeto_weightedGame_iff` identifies veto players of $[q; w]$ as those without whom the others weigh less than $q$ (**ATLAS**).

## Exercises

1. **(a)** For $[4; 2, 2, 1]$ list the winning coalitions, the pivot of each order, and $\varphi$.
2. **(a)** OR Example 295.3: one party with $m - 1$ seats and $m$ parties with one seat each, quota $m$. Compute the large party's power for $m = 3$ and compare with OR Example 294.1.
3. **(a)** In $[4; 1, 2, 1, 0]$ (quota equal to the total weight), compute every player's power.
4. **(b)** Show that $[q; w]$ fails normalization when $q \le 0$ and is not simple when $q > w(N)$. What is every player's power in $[5; 1, 1, 1]$?
5. **(b)** Find the core of $[3; 2, 1, 1]$ and of $[2; 1, 1, 1]$ from Theorem 12.8.
6. **(c)** Prove Propositions 12.3 and 12.4 and Theorem 12.5.
7. **(c)** Prove Theorem 12.6 and Proposition 12.7.
8. **(c)** Prove Theorem 12.8.
9. **(c)** Prove OR's formula $(m - 1)/(m + 1)$ for Example 295.3.

## Solutions

1. Weights $(2, 2, 1)$, quota $4$: the winning coalitions are $\{1, 2\}$ and $N$. In every order the pivot is whichever of players 1 and 2 arrives second, since weight $4$ is reached exactly then and not before. Each of the orders $(1, 2, 3), (1, 3, 2), (3, 1, 2)$ makes 2 pivotal and the other three make 1 pivotal, so $\varphi = (1/2, 1/2, 0)$. Player 3 has a vote and no power: a swing would need $3 \le w(S) < 4$ with $S \subseteq \{1, 2\}$, but $w(S) \in \{0, 2, 4\}$.
2. $m = 3$: $[3; 2, 1, 1, 1]$. The large party is pivotal unless it is first (weight $2 < 3$) or last (the others already have $3$): $24 - 2 \cdot 6 = 12$ orders, power $1/2 = (m - 1)/(m + 1)$. This is OR Example 294.1 with the large party relabeled.
3. The winning coalitions are $\{1, 2, 3\}$ and $N$: player 4 has weight $0$ and is null. Among players 1, 2, 3 the pivot is whichever arrives last, so by symmetry each has power $1/3$: $\varphi = (1/3, 1/3, 1/3, 0)$, although player 2 has twice the weight of 1 and 3.
4. If $q \le 0$ then $w(\varnothing) = 0 \ge q$ makes $\varnothing$ winning. If $q > w(N)$ then $v(N) = 0$. In $[5; 1, 1, 1]$ no coalition wins, $v \equiv 0$, every player is null and has power $0$; the game is not simple in OR's sense.
5. $[3; 2, 1, 1]$: player $A$ (weight 2) is in every winning coalition ($\{B, C\}$ has weight $2 < 3$), and $B$, $C$ are not ($\{A, C\}$ and $\{A, B\}$ win). So $V = \{A\}$ and the core is $\{(1, 0, 0)\}$. $[2; 1, 1, 1]$: every pair wins, so no player is in every winning coalition; the core is empty.
6. Proposition 12.3: $q > 0$ gives $v(\varnothing) = 0$; $q \le w(N)$ gives $v(N) = 1$; if $S \subseteq T$ then $w(S) \le w(T)$ because weights are nonnegative, so $v(S) \le v(T)$. Proposition 12.4: by monotonicity $\Delta_i(S) = v(S \cup \{i\}) - v(S) \in \{0, 1\}$, and it is $1$ exactly when $v(S) = 0$ and $v(S \cup \{i\}) = 1$. Theorem 12.5: by Definition 291.2, $\varphi_i = \frac{1}{n!}\sum_\pi \Delta_i(P_i(\pi))$, and each term is $1$ or $0$ according to whether $i$ is pivotal. In each order the prefix worths go from $v(\varnothing) = 0$ to $v(N) = 1$ and never decrease, so they jump from $0$ to $1$ exactly once.
7. Theorem 12.6: (i)$\Leftrightarrow$(ii) by Theorem 12.5. (ii)$\Rightarrow$(iii): the predecessor set of $i$ in such an order loses and wins once $i$ joins, i.e. $w(S) < q \le w(S) + w_i$. (iii)$\Rightarrow$(ii): list $S$ first in any order, then $i$, then the rest; $i$ is pivotal. Proposition 12.7: if $w_i = 0$ then $w(S \cup \{i\}) = w(S)$, so $i$ is null and $\varphi_i = 0$ by Theorem 6.4. Exercise 1 has a player with weight $1$ and power $0$.
8. (a) For each $i$ pick a winning $S_i \not\ni i$. If $x$ is in the core, singletons give $x_j \ge v(\{j\}) \ge 0$, and $x(S_i) \ge 1 = x(N)$ gives $x(N \setminus S_i) \le 0$, hence $x_i = 0$. Then $x(N) = 0 \ne 1$. (b) The same argument gives $x \ge 0$ and $x_i = 0$ for $i \notin V$, and feasibility gives $x(N) = 1$. Conversely, such an $x$ has $x(S) \ge 0 = v(S)$ for losing $S$, and $x(S) \ge x(V) = 1 = v(S)$ for winning $S$, because every winning $S$ contains $V$.
9. There are $n = m + 1$ players, and the small parties have weight $1$ each. The large party (weight $m - 1$) is pivotal exactly when its predecessors $P$ satisfy $m - (m - 1) \le w(P) < m$, i.e. $1 \le |P| \le m - 1$: when it is neither first nor last. It is first in $m!$ orders and last in $m!$ orders, so it is pivotal in $(m + 1)! - 2 \cdot m!$ orders, and its power is $1 - 2/(m + 1) = (m - 1)/(m + 1)$.

## Checked in Lean

- Theorem 12.8 without monotonicity: [SimpleGame.lean](../../../MathlibExtTest/GameTheory/SimpleGame.lean) checks a non-monotone simple game whose veto player gets the whole core $(1, 0, 0)$, a two-player dictator (a veto player with core allocation $(1, 0)$, the equal split rejected, positive power for the dictator and none for the other player), and that the zero game is not simple.
- Proposition 12.7, and smaller two-player analogues of Exercises 3–4: [WeightedVoting.lean](../../../MathlibExtTest/GameTheory/WeightedVoting.lean) checks that a weightless player is null with power $0$ and no swing, that with the quota equal to the total weight both players of $[3; 1, 2]$ have a veto and the core is nonempty, and that with the quota above the total weight the game is zero-one and monotone but not simple and every player has power $0$. These are not the games of Exercises 3 and 4; Exercise 3's $[4; 1, 2, 1, 0]$ and Exercise 4's general quota conditions have written solutions, and Exercise 4's $[5; 1, 1, 1]$ is checked in Week 14.
- A vote count is not power: [WeightedVotingExamples.lean](../../../MathlibExtTest/GameTheory/WeightedVotingExamples.lean) checks that $[3; 2, 2, 1]$ is $[2; 1, 1, 1]$, so the player with one vote of five has power $1/3$, and that in $[3; 2, 1, 1]$ the player with half the votes has power $2/3$.
- Exercise 5: Week 13's `isCoreAllocation_vetoGame_iff` and `not_exists_isCoreAllocation_majorityGame`.
- Theorem 12.5's second sentence: [UniquePivot.lean](../../../MathlibExtTest/GameTheory/UniquePivot.lean) checks that every order of $[3; 2, 1, 1]$ has exactly one pivot (in the order $1, 2, 3$ it is player $2$, although player $3$ also completes a winning coalition), that the pivot counts add up to $3! = 6$, that with the quota equal to the total weight the last voter is the pivot, that with the quota above it no order has a pivot, and that a non-monotone simple game in which only $\{1\}$ and $N$ win (one completion of the example in 12.1) has an order with two pivots, although every order has at least one.
- Exercise 1: [WeightedVotingVariants.lean](../../../MathlibExt/GameTheory/WeightedVotingVariants.lean) proves for $[4; 2, 2, 1]$ that only $\{1, 2\}$ and $N$ win (`MathlibExt.GameTheory.WeightedVotingVariants.smallVoterGame_charFun`), that player $3$ is null (`MathlibExt.GameTheory.WeightedVotingVariants.isNullPlayer_smallVoterGame_two`), and $\varphi = (1/2, 1/2, 0)$ (`MathlibExt.GameTheory.WeightedVotingVariants.shapleyFormula_smallVoterGame`); [the test file](../../../MathlibExtTest/GameTheory/WeightedVotingVariants.lean) checks that in each order the later of players $1$ and $2$ is pivotal, so player $3$ never is.
- Exercises 2 and 9: [LargePartyVoting.lean](../../../MathlibExt/GameTheory/LargePartyVoting.lean) proves for every $m \ge 1$ that the large party is pivotal exactly when it is neither first nor last (`MathlibExt.GameTheory.LargePartyVoting.isPivotal_largePartyGame_iff`), in $(m + 1)! - 2\,m!$ orders (`MathlibExt.GameTheory.LargePartyVoting.card_pivotalOrders_largePartyGame`), with power $(m - 1)/(m + 1)$ (`MathlibExt.GameTheory.LargePartyVoting.shapleyFormula_largePartyGame_zero`); each small party has power $2/(m(m + 1))$ (`MathlibExt.GameTheory.LargePartyVoting.shapleyFormula_largePartyGame_succ`).
- The tests [WeightedVotingVariants.lean](../../../MathlibExtTest/GameTheory/WeightedVotingVariants.lean) and [LargePartyVoting.lean](../../../MathlibExtTest/GameTheory/LargePartyVoting.lean) check these on concrete sizes.

## Boundary mistakes

- **A vote count is not power.** $[4; 2, 2, 1]$ gives a weight-1 player no power; $[4; 1, 2, 1, 0]$ gives a weight-2 player the same power as weight-1 players.
- **Zero weight versus zero power.** Zero weight implies zero power (null player); the converse fails.
- **Forgetting the quota conditions.** $q \le 0$ makes the empty coalition win; $q > w(N)$ makes no coalition win. Neither is a normalized simple game.
- **Assuming simple games are monotone.** OR's definition does not require it; Theorem 12.8 holds without it, Theorem 12.5's "exactly one pivot" uses it.
- **Mixing the theorem with its complexity.** Theorem 12.6 says when power is positive; how hard that is to decide depends on how $[q; w]$ is written down, and ATLAS states the decision problem separately (Week 14).
