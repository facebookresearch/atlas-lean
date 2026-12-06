# Where fictitious play stops: Shapley's game

J. Robinson, *An Iterative Method of Solving a Game*, Annals of Mathematics (2) 54 (1951), 296–301, proved that in a finite two-player zero-sum game, discrete fictitious play drives the normalized upper and lower brackets to the value of the game. The natural general-sum guess is that the empirical frequencies of play approach the set of Nash equilibria. Shapley refuted it with a three-by-three game. This unit states his counterexample exactly and links each claim to a checked Lean declaration in [`MathlibExt/GameTheory/ShapleyFictitiousPlay.lean`](../../../MathlibExt/GameTheory/ShapleyFictitiousPlay.lean).

**Source.** L. S. Shapley, *Some Topics in Two-Person Games*, Advances in Game Theory, Annals of Mathematics Studies 52 (1964), 1–28: the Introduction (outcome table and the claim that play stays "a finite distance away" from the equilibrium) and §5.2 (simultaneous moves, first choice pair `11`, any tie-breaking rule).

## The game

Shapley's Introduction gives the outcome table below. Player I (rows) ranks `A > B > C`; player II (columns) ranks `B > A > C`. Scoring each ranking `2, 1, 0` gives the payoff pairs (I, II). Rows and columns are numbered `0, 1, 2`, so Shapley's `11` is `(0, 0)`.

| | 0 | 1 | 2 |
|---|---|---|---|
| **0** | A (2, 1) | C (0, 0) | B (1, 2) |
| **1** | B (1, 2) | A (2, 1) | C (0, 0) |
| **2** | C (0, 0) | B (1, 2) | A (2, 1) |

These scores satisfy the strict inequalities of Shapley's §5.2 class. Positive affine rescalings preserve best responses, but an arbitrary order-preserving rescoring need not (against column counts `(1, 0, 3)`, scores `2, 1, 0` favor row 2 while `4, 3, 0` favor row 0), so the results and constants below are for this scoring. The game is not constant-sum (`not_constantSum`): outcome `C` pays 0 in total, `A` and `B` pay 3. The only Nash equilibrium is the uniform pair (`isBimatrixNash_iff`, `nashSet_eq`, in the sense of `IsBimatrixNash`), where each player's expected payoff is 1.

This is not the 0–1 table of Shapley's §5.3, where player I's payoff matrix is the identity. That table fails §5.2's strict inequalities and needs a finer analysis; nothing below depends on it.

## The process and the object that fails to converge

`IsFictitiousPlay r c`: round 0 is `(0, 0)`; at each round `t ≥ 1`, both players move simultaneously, each playing some pure best response to the opponent's counts over rounds `0, …, t − 1`. Ties may be broken by any rule, even one that changes over time; every theorem holds for every such path, and `exists_isFictitiousPlay` builds one.

The object is the pair of **empirical marginal frequencies** `(empirical r t, empirical c t)`, where `empirical a t i` is the fraction of rounds before `t` at which `a` played `i`. These are probability vectors for `t ≥ 1`; at `t = 0` there is no history and the Lean definition returns the zero vector. A cycle of pure actions alone would prove nothing about it (see the quiz).

| Claim | Declaration |
|---|---|
| For every `t ≥ 1`, the marginal pair is more than `1/6` from the uniform pair in the sup metric (constant derived here for these scores) | `one_sixth_lt_dist` |
| For every `t ≥ 1`, its distance to the Nash set exceeds `1/6`: a quantitative form of Shapley's "finite distance away", not his constant | `one_sixth_lt_infDist_nashSet` |
| The distance to the Nash set does not tend to 0 | `not_tendsto_infDist_nashSet` |
| The marginal pair has no limit at all | `not_tendsto_empirical` |
| The product of the marginals stays more than `1/18` from the equilibrium product law | `one_eighteenth_lt_dist_product` |
| The realized joint law never charges an outcome-`C` cell; the equilibrium product gives each `1/9` | `jointCount_eq_zero_of_outcome_eq_C`, `uniform_mul_uniform` |

Shapley's §5.2 also proves that run lengths grow at least exponentially and states that the empirical strategies approach limit cycles; §5.3 computes and draws those cycles for the separate 0–1 example. None of this is claimed here, and neither is the continuous-time version.

## Proof method

1. **Phases.** From `t = 1` on (the opening is forced, and at `t = 0` all scores are zero), the six cumulative scores (three per player) stay in a region describing the cycle `(0,0) → (0,2) → (2,2) → (2,1) → (1,1) → (1,0)`, where only the one challenger may tie the leader. Any pair of best responses keeps them there and realizes outcome `A` or `B` (`cycleInvariant_bump_and_paySum_eq_three`, a finite case analysis).
2. **Lyapunov bound.** So the sum of the two best cumulative scores grows by at least 3 a round. After the opening both best scores are 2, so the sum is at least `3t + 1` (`cycleInvariant_counts_and_bestScoreSum_ge`), and the normalized best payoffs sum to strictly more than 3.
3. **Distance.** Within sup-distance `δ` of the uniform pair each best payoff is at most `1 + 3δ`, so `2 + 6δ > 3` and `δ > 1/6`.
4. **No limit.** A limit of fictitious play uses only pure best responses to the other limit: a strictly worse action is eventually never played, so its frequency tends to 0 (`complementary_of_tendsto_row`, `complementary_of_tendsto_col`). Such a pair is the uniform pair (`uniform_of_complementary`), which step 3 excludes.

Compare with Robinson's theorem: in a zero-sum game the row player's best normalized payoff is the upper bracket and the negative of the column player's best normalized payoff is the lower bracket, so the sum of the two players' best normalized payoffs is the bracket gap, which tends to 0. Here the same sum stays above 3, while at the equilibrium it is 2.

## Exercise and diagnostics

**Compute.** With ties broken toward the lowest index, play the first seven rounds. After the forced opening, at which round do two rows tie for player I's best response? What is the empirical pair at `t = 4`, and how far is it from uniform? *Answer:* plays `(0,0), (0,2), (0,2), (0,2), (2,2), (2,2), (2,2)`; at round 3 player I's scores are `(4, 1, 4)`, a tie between rows 0 and 2, broken to row 0 (choosing row 2 instead also keeps the phase invariant); at `t = 4` the frequencies are `(1, 0, 0)` and `(1/4, 0, 3/4)`, at sup-distance `|1 − 1/3| = 2/3`. The plays, scores and frequencies are checked in the test file [`MathlibExtTest/GameTheory/ShapleyFictitiousPlay.lean`](../../../MathlibExtTest/GameTheory/ShapleyFictitiousPlay.lean).

**Joint law versus marginals.** The realized joint law (the counts of profiles divided by `t ≥ 1`) has the empirical marginals as its marginals, so its convergence to `uniform ⊗ uniform` would be a stronger claim than marginal convergence. Here it never charges the three `C` cells, which carry `1/3` of the equilibrium product (`jointCount_eq_zero_of_outcome_eq_C`). Why does that alone not prove that the marginals fail to converge? (A uniform cycle over the six other cells has uniform marginals; `one_sixth_lt_dist` is what excludes it.)

**Quiz.** The sequence `0, 1, 0, 1, …` never settles on an action, yet its empirical frequency of `0` is exactly `1/2` at every positive even time and `(n + 1)/(2n + 1)` at time `2n + 1` (`counts_alt`, `counts_alt_odd` in the test file), so its empirical frequencies converge to `(1/2, 1/2, 0)`. What, beyond cycling actions, must be shown before concluding that fictitious play fails to converge?
