# Computation of equilibria in repeated-move games

[Start the 14-week course: Learning Dynamics in Games](../../blueprint/roadmap/GameTheory/noncooperative-games/no-regret-dynamics/learning-dynamics-in-games/README.md). Each unit names what was observed, what is compared and what is guaranteed. In the [final Lean lab](examples/RepeatedMoveGames.lean), the least external, pairwise and all-map tolerances of the same record are $0$, $1/3$ and $1$.

## Lean prerequisites and worked problems

Use this guide with the week’s lesson, which gives the game or loss sequence. Read the prerequisite declarations and try the problem before opening its checked solution.

| Week | Prerequisite declarations | Problem and checked solution |
| --- | --- | --- |
| 1. Stage-game payoffs | [`single_payoff_single`](../../MathlibExt/GameTheory/CumulativeBestResponse.lean#L76) | [Score both rows against the history 0, 1, 1. Which row leads?](../../MathlibExtTest/GameTheory/CumulativeBestResponse.lean#L20-L49) |
| 2. Empirical joint play | [`IsDistribution`](../../MathlibExt/GameTheory/NoRegretDynamics.lean#L73), [`empirical`](../../MathlibExt/GameTheory/NoRegretDynamics.lean#L89) | [Compare off-diagonal mass in a two-round record with the product of its marginals.](../../MathlibExtTest/GameTheory/EmpiricalJointLaw.lean#L24-L36) |
| 3. Following a leader | [`cumScore`](../../MathlibExt/GameTheory/CumulativeBestResponse.lean#L131), [`cumLoss`](../../CSLibExt/MachineLearning/FollowTheLeader.lean#L78) | [Separate a ten-round regret lower bound from the lookahead player’s guarantee.](../../CSLibExtTest/MachineLearning/FollowTheLeader.lean#L27-L50) |
| 4. Robinson’s theorem | [`FollowTheLeader.IsFictitiousPlay`](../../CSLibExt/MachineLearning/FollowTheLeader.lean#L384), [`matrixGame_minimax`](../../MathlibExt/GameTheory/ZeroSumMinimax.lean#L120) | [Check the two-round rock-paper-scissors prefix. Have its normalized bounds reached the value?](../../MathlibExtTest/GameTheory/FictitiousPlay/Robinson.lean#L157-L185) |
| 5. Shapley’s counterexample | [`ShapleyFictitiousPlay.IsFictitiousPlay`](../../MathlibExt/GameTheory/ShapleyFictitiousPlay.lean#L208) | [Start at (0, 0). Both players break ties by choosing the lowest-index best response. After four plays, what are the empirical marginals and their maximum-coordinate distance from the uniform pair?](../../MathlibExtTest/GameTheory/ShapleyFictitiousPlay.lean#L16-L52) |
| 6. Deviation classes | [`regret`](../../MathlibExt/GameTheory/NoRegretDynamics.lean#L93), [`switchGain`](../../MathlibExt/GameTheory/CorrelatedEquilibrium.lean#L75) | [On two mismatches, compare the best fixed action with flipping both recommendations.](../../MathlibExtTest/GameTheory/EmpiricalDeviations.lean#L39-L67) |
| 7. Hedge | [`externalRegret`](../../MathlibExt/GameTheory/Regret.lean#L127), [`update`](../../CSLibExt/MachineLearning/Hedge.lean#L70) | [On two rounds of costs (0, 2), normalize before updating. How much does the algorithm pay?](../../CSLibExtTest/MachineLearning/HedgeTuningTests.lean#L67-L82) |
| 8. Bandit feedback | [`roundLoss`](../../CSLibExt/MachineLearning/Hedge.lean#L91), [`exp3Prob`](../../CSLibExt/MachineLearning/Bandit/Exp3.lean#L79) | [Four arms start equally likely. If the observed arm pays 3/4, what are the estimates for that arm and for an unplayed arm?](../../CSLibExtTest/MachineLearning/Bandit/Exp3FeedbackTests.lean#L34-L44) |
| 9. External regret and CCE | [`sum_empirical_mul`](../../MathlibExt/GameTheory/NoRegretDynamics.lean#L98), [`IsCoarseCorrelatedEq`](../../MathlibExt/GameTheory/NoRegretDynamics.lean#L81) | [For the mismatched history, check a CCE tolerance of one half and refute zero.](../../MathlibExtTest/GameTheory/EmpiricalDeviations.lean#L97-L115) |
| 10. Internal and swap regret | [`condRegret`](../../MathlibExt/GameTheory/CorrelatedEquilibrium.lean#L199), [`productDist`](../../MathlibExt/GameTheory/CorrelatedEquilibrium.lean#L256) | [Reverse one player’s two biases. Which all-map tolerance survives: one quarter or one eighth?](../../MathlibExtTest/GameTheory/EmpiricalDeviationsMixed.lean#L300-L318) |
| 11. Regret matching | [`condRegret`](../../MathlibExt/GameTheory/CorrelatedEquilibrium.lean#L199), [`regretMatching`](../../MathlibExt/GameTheory/RegretMatching.lean#L115) | [Compute the row player’s next-action probabilities after three diagonal plays at μ = 9.](../../MathlibExt/GameTheory/RegretMatchingCyclic.lean#L85-L107) |
| 12. Zero-sum saddle gaps | [`externalRegret`](../../MathlibExt/GameTheory/Regret.lean#L127), [`avgStrategy`](../../MathlibExt/Probability/LearningTheory/NoRegretEquilibrium.lean#L54) | [Compare the averaged gap after six and eight rounds with the last-profile gap.](../../MathlibExtTest/GameTheory/MatrixGameCycling.lean#L44-L67) |
| 13. The continuous-time limit | [`update`](../../CSLibExt/MachineLearning/Hedge.lean#L70), [`IsSolution`](../../Domains/Biology/Dynamics/Replicator.lean#L65) | [Calculate the derivative at zero, then replace the learning rate h by 3h.](../../DomainsTest/Biology/Dynamics/ReplicatorExpStep.lean#L93-L106) |
| 14. Recommendation audit | [`IsCoarseCorrelatedEq`](../../MathlibExt/GameTheory/NoRegretDynamics.lean#L81), [`IsCorrelatedEq`](../../MathlibExt/GameTheory/CorrelatedEquilibrium.lean#L82), [`IsSwitchingCorrelatedEq`](../../MathlibExt/GameTheory/ApproximateCorrelatedSmoothness.lean#L47) | [Find the three least tolerances for the same diagonal law. Which deviations does each rule out?](examples/RepeatedMoveGames.lean#L24-L62) |

## Run the capstone

From the repository root, build the imports and check the three error thresholds:

```sh
lake build MathlibExtTest.GameTheory.CyclicRecommendation MathlibExt.GameTheory.ApproximateCorrelatedSmoothness
lake env lean docs/teaching/examples/RepeatedMoveGames.lean
```
