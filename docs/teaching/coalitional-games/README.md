# Coalitional games and the Shapley value: a fourteen-week course

A seller holds one unit of a good that two buyers each value at one. The Shapley value pays the seller $2/3$ and each buyer $1/6$; the core pays the seller everything. Which answer is right depends on the question asked: what is fair on average over orders of arrival, or what no coalition can improve on. By the end of the course you should be able to compute both answers for small games by hand, prove when they agree, certify when the core is empty, and say how hard these questions become when the game arrives as a weighted vote or a weighted graph instead of a table.

This is an upper-division course for mathematics, economics and computer science students. Each week states its objectives and has a lesson, graduated exercises from calculation to proof, worked solutions, a list of the Lean declarations and checked examples that verify its results, and a list of boundary mistakes: plausible claims that fail at an edge case or under a different convention. It is not a reading list; the readings are there to check the definitions against.

**Before starting.** You need finite sums and their interchange, permutations and the counts $n!$ and $\binom{n}{k}$, linear independence and bases of a finite-dimensional real vector space, and written proofs by induction. Week 9 uses linear programming duality; the statement you need is given there. Week 14 uses the definitions of the classes P and NP and of polynomial-time many-one reductions.

## Conventions

- $N$ is a finite set of players and $n = |N|$. A **game** is a function $v$ from subsets of $N$ to $\mathbb{R}$ with $v(\varnothing) = 0$. Osborne and Rubinstein define $v$ on nonempty coalitions only (Definition 257.1); we extend their games by $v(\varnothing) = 0$. ATLAS's [cooperative game with transferable utility](../../../blueprint/roadmap/GameTheory/cooperative-games/shapley-value/coop-game.md) has the same normalization.
- For a payoff profile $x \in \mathbb{R}^N$ and a coalition $S$, $x(S) = \sum_{i \in S} x_i$, so $x(\varnothing) = 0$.
- **Worth orientation** (Osborne and Rubinstein): $v(S)$ is what $S$ can divide, and a coalition objects when it can get more. **Cost orientation** (Jain and Mahdian): $c(S)$ is what serving $S$ costs, and a coalition objects when it is charged more. Negating worths and payoffs turns one into the other (Week 9).
- $\Delta_i(S) = v(S \cup \{i\}) - v(S)$ for $i \notin S$ is player $i$'s **marginal contribution** to $S$.
- Players $A, B, C$ or $1, 2, \dots$ name players; $[q; w_1, \dots, w_n]$ is the weighted voting game with quota $q$ and weights $w_i$ (Week 12).

Every result in the lessons carries one of these labels.

| Label | Meaning |
| --- | --- |
| **ATLAS** | The result is a Lean declaration in this repository, named in the lesson; its statement is the one given, or the lesson says how they differ. |
| **Course proof** | Proved in full in the lesson or its solutions. A result labeled both ways has a written proof and a Lean proof. |
| **Cited** | A published result stated with its locator and not proved here. |
| **ATLAS wanted** | A Lean statement in this repository recorded without proof. |
| **Open** | A problem that, as of the date given, has no accepted solution. |

## Sources

Locators below were checked against these editions.

- **[OR]** Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994). Chapter 13, *The Core*, pp. 257–263; Chapter 14, *Stable Sets, the Bargaining Set, and the Shapley Value*, §14.2 p. 278 (imputations) and §14.4 pp. 289–296. The authors distribute the book free for personal use: [author's book page](https://arielrubinstein.tau.ac.il/books.html), [book site](https://www.economics.utoronto.ca/osborne/cgt/).
- **[AGT]** Kamal Jain and Mohammad Mahdian, "Cost Sharing," Chapter 15 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), pp. 385–410: §15.2.1 pp. 387–389, §15.6.1 p. 403, §15.6.2 p. 404. [Text](https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf).
- **[DP]** X. Deng and C. H. Papadimitriou, "On the Complexity of Cooperative Solution Concepts," *Mathematics of Operations Research* 19(2) (1994), 257–266, [doi:10.1287/moor.19.2.257](https://doi.org/10.1287/moor.19.2.257): Theorem 1 p. 259, Lemmas 1–3 and Theorem 2 pp. 259–260.
- **[MM]** Y. Matsui and T. Matsui, "NP-completeness for calculating power indices of weighted majority games," *Theoretical Computer Science* 263 (2001), 305–310, [doi:10.1016/S0304-3975(00)00251-6](https://doi.org/10.1016/S0304-3975(00)00251-6): §2 (definitions), §4 problem SS1 and Theorem 3.
- **[SS]** L. S. Shapley and M. Shubik, "A Method for Evaluating the Distribution of Power in a Committee System," *American Political Science Review* 48(3) (1954), 787–792, [doi:10.2307/1951053](https://doi.org/10.2307/1951053).
- **[Cook]** Stephen Cook, "The P versus NP Problem," the Clay Mathematics Institute's official problem description, §1, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf); status on the [Millennium Prize Problems page](https://www.claymath.org/millennium-problems/).

The two textbooks disagree in places, and the lessons say which convention they follow each time. The main ones: OR's "dummy" is a player whose every marginal contribution equals its own worth, while AGT's "dummy" (Definition 15.25) is a player whose marginal contributions are all zero, which the lessons call a **null player**. OR builds efficiency into the word "value" (p. 290); AGT's Definition 15.25 does not, and asks for nonnegative cost shares. OR's feasibility is an exact division, $x(S) = v(S)$ (p. 258), not free disposal.

## Weeks

| Week | Lesson | Uses | Main results |
| --- | --- | --- | --- |
| 1 | [Worth, agreements and normalization](week-01-worth-and-normalization.md) | none | Additive games; cohesive versus superadditive; normalization does not give monotonicity |
| 2 | [Payoffs, feasibility and imputations](week-02-payoffs-and-imputations.md) | 1.4 | Exact versus disposable feasibility; when imputations exist; coalition bounds force efficiency |
| 3 | [Blocking and the core](week-03-blocking-and-the-core.md) | 2.2, 2.6 | A nonempty coalition blocks exactly when its worth exceeds its payoff; the empty coalition never blocks |
| 4 | [One order of arrival](week-04-one-order-of-arrival.md) | 1.2 | Prefix telescoping: every marginal vector divides $v(N)$ exactly |
| 5 | [Counting orders and the subset formula](week-05-counting-orders.md) | 4.3 | $s!(n-1-s)!$ orders per predecessor set; Shapley's subset formula; efficiency |
| 6 | [Axioms, dummies and null players](week-06-axioms-and-dummies.md) | 4.3, 5.3 | Interchangeable players, dummies, null players; what the Shapley value does and does not guarantee |
| 7 | [Unanimity games and uniqueness](week-07-unanimity-basis-and-uniqueness.md) | 5.3, 6.3, 6.4 | Dividends; uniqueness among efficient additive values with no homogeneity assumption |
| 8 | [Fractional balancing](week-08-fractional-balancing.md) | 2.6, 3.3 | Weak duality; partitions cannot see fractional violations |
| 9 | [The core as a linear program](week-09-core-linear-program.md) | 8.3 | Bondareva–Shapley in worth and cost orientation; a strict-gap certificate for an empty core |
| 10 | [Convex games](week-10-convex-games.md) | 3.3, 4.3 | Lattice and marginal forms of convexity; every marginal vector is in the core |
| 11 | [Shapley allocations inside and outside the core](week-11-shapley-and-the-core.md) | 5.3, 9.1, 10.3 | Convexity puts the Shapley value in the core; a nonempty core need not contain it |
| 12 | [Voting and pivotality](week-12-voting-and-pivotality.md) | 5.3, 6.2, 8.3 | Power as pivot counts; positive power and swing coalitions; veto players and the core |
| 13 | [Capstone: acceptance is a second calculation](week-13-capstone.md) | 3.3, 5.3, 8.3, 12.5, 12.8 | $[3;2,1,1]$ and $[2;1,1,1]$ worked end to end |
| 14 | [Encoding, computation and the research boundary](week-14-encoding-and-complexity.md) | 5.3, 12.6, 13 | Table, oracle, vote and graph inputs; positive power is NP-complete; dated frontier |

"Uses" names the numbered results each lesson relies on: 4.3 is result 3 of Week 4. A semester can run Weeks 1–7 as a unit on values and Weeks 8–11 as a unit on the core, with Weeks 12–14 joining them.

## Assessment

Each week's exercises run from **(a)** calculation through **(b)** construction to **(c)** proof. A weekly set of one exercise of each level fits a one-hour problem class. Solutions follow the exercises in each lesson; try each before reading its solution. Each lesson's "Checked in Lean" section names the declarations and the compiled examples in `MathlibExtTest/GameTheory` that check its results and exercises, and says which have written solutions only. Week 13 is a take-home capstone graded on the second calculation it asks for: having found an allocation, check it against every coalition.

## Results in ATLAS that the course uses

The table lists the modules whose declarations the lessons name; each lesson states them in its own words.

| Lesson | Declaration | Source file |
| --- | --- | --- |
| 1 | `MathlibExt.GameTheory.ShapleyValue.CoopGame` | [ShapleyValue.lean](../../../MathlibExt/GameTheory/ShapleyValue.lean) |
| 2 | `MathlibExt.GameTheory.Nucleolus.preimputations`, `MathlibExt.GameTheory.Nucleolus.imputations` | [Nucleolus.lean](../../../MathlibExt/GameTheory/Nucleolus.lean) |
| 2, 3 | `MathlibExt.GameTheory.ShapleyValue.CoopGame.toNTUGame`, `MathlibExt.GameTheory.ShapleyValue.CoopGame.mem_feasible_toNTUGame`, `MathlibExt.GameTheory.ShapleyValue.CoopGame.blocks_toNTUGame_iff`, `MathlibExt.GameTheory.ShapleyValue.CoopGame.mem_core_toNTUGame_iff`, `MathlibExt.GameTheory.NTUGame.Blocks`, `MathlibExt.GameTheory.NTUGame.not_blocks_empty` | [NontransferableUtility.lean](../../../MathlibExt/GameTheory/NontransferableUtility.lean) |
| 3, 9, 11 | `MathlibExt.GameTheory.BondarevaShapleyWanted.IsCoreAllocation`, `MathlibExt.GameTheory.BondarevaShapleyWanted.isCoreAllocation_iff_sum_le`, `MathlibExt.GameTheory.BondarevaShapleyWanted.IsBalanced`, `MathlibExt.GameTheory.BondarevaShapleyWanted.bondareva_shapley` | [BondarevaShapley.lean](../../../MathlibExt/GameTheory/BondarevaShapley.lean) |
| 5 | `MathlibExt.GameTheory.ShapleyValue.shapleyWeight`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_apply`, `MathlibExt.GameTheory.ShapleyValue.shapleyWeight_telescope`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_isEfficient` | [ShapleyValueFormula.lean](../../../MathlibExt/GameTheory/ShapleyValueFormula.lean) |
| 5 | `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_eq_average_marginal` | [ShapleyRandomOrder.lean](../../../MathlibExt/GameTheory/ShapleyRandomOrder.lean) |
| 6, 7 | `MathlibExt.GameTheory.ShapleyValue.IsNullPlayer`, `MathlibExt.GameTheory.ShapleyValue.IsEfficient`, `MathlibExt.GameTheory.ShapleyValue.IsSymmetric`, `MathlibExt.GameTheory.ShapleyValue.SatisfiesNullPlayerAxiom`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_satisfiesNullPlayerAxiom`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_isSymmetric`, `MathlibExt.GameTheory.ShapleyValue.shapley_characterization`, `MathlibExt.GameTheory.ShapleyValue.eq_shapleyFormula` | [ShapleyValue.lean](../../../MathlibExt/GameTheory/ShapleyValue.lean), [ShapleyValueFormula.lean](../../../MathlibExt/GameTheory/ShapleyValueFormula.lean) |
| 8, 9 | `MathlibExt.GameTheory.ApproximateCore.IsBalancedWeights`, `MathlibExt.GameTheory.ApproximateCore.isBalancedWeights_indicator`, `MathlibExt.GameTheory.ApproximateCore.IsIntegralBalancedWeights`, `MathlibExt.GameTheory.ApproximateCore.isBalanced_iff_forall_isBalancedWeights`, `MathlibExt.GameTheory.ApproximateCore.IsGammaCore`, `MathlibExt.GameTheory.ApproximateCore.isGammaCore_one_iff_isCoreAllocation` | [ApproximateCore.lean](../../../MathlibExt/GameTheory/ApproximateCore.lean) |
| 10 | `MetaMathlibExt.SetFunction.IsSupermodularOn` | [Supermodular.lean](../../../MathlibExt/Combinatorics/SetFunction/Supermodular.lean) |
| 11, 14 | `MathlibExt.GameTheory.GraphGame.WeightedGraph.toGame`, `MathlibExt.GameTheory.GraphGame.WeightedGraph.halfDegree`, `MathlibExt.GameTheory.GraphGame.WeightedGraph.cutWeight`, `MathlibExt.GameTheory.GraphGame.WeightedGraph.shapleyFormula_toGame`, `MathlibExt.GameTheory.GraphGame.WeightedGraph.exists_isCoreAllocation_iff`, `MathlibExt.GameTheory.GraphGame.WeightedGraph.isCoreAllocation_shapleyFormula_iff`, `MathlibExt.GameTheory.GraphGame.WeightedGraph.solution_concepts` | [WeightedGraphGame.lean](../../../MathlibExt/GameTheory/WeightedGraphGame.lean) |
| 2, 3 | `MathlibExt.GameTheory.ShapleyValue.CoopGame.blocks_iff_exact_division`, `MathlibExt.GameTheory.BondarevaShapleyWanted.IsCoreAllocation.mem_imputations` | [ExactCoalitionBlocking.lean](../../../MathlibExt/GameTheory/ExactCoalitionBlocking.lean) |
| 4, 5 | `MathlibExt.GameTheory.ShapleyValue.predecessors`, `MathlibExt.GameTheory.ShapleyValue.orderPrefix`, `MathlibExt.GameTheory.ShapleyValue.marginalVector`, `MathlibExt.GameTheory.ShapleyValue.sum_marginalVector_orderPrefix`, `MathlibExt.GameTheory.ShapleyValue.sum_marginalVector`, `MathlibExt.GameTheory.ShapleyValue.card_orders_predecessors_eq`, `MathlibExt.GameTheory.ShapleyValue.card_orders_predecessors_eq_of_mem`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_eq_average_marginalVector` | [ShapleyRandomOrder.lean](../../../MathlibExt/GameTheory/ShapleyRandomOrder.lean) |
| 1, 6, 7 | `MathlibExt.GameTheory.ShapleyValue.IsDummy`, `MathlibExt.GameTheory.ShapleyValue.AreInterchangeable`, `MathlibExt.GameTheory.ShapleyValue.IsCohesive`, `MathlibExt.GameTheory.ShapleyValue.isNullPlayer_iff_isDummy_and`, `MathlibExt.GameTheory.ShapleyValue.AreInterchangeable.charFun_swap_image`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_eq_of_areInterchangeable`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_of_isDummy`, `MathlibExt.GameTheory.ShapleyValue.shapleyFormula_unanimity`, `MathlibExt.GameTheory.ShapleyValue.linearIndependent_unanimity`, `MathlibExt.GameTheory.ShapleyValue.mobiusCoeff_unique`, `MathlibExt.GameTheory.ShapleyValue.eq_ite_of_smul_unanimity`, `MathlibExt.GameTheory.ShapleyValue.eq_shapleyFormula_of_additive`, `MathlibExt.GameTheory.ShapleyValue.eq_average_marginal_of_additive`, `MathlibExt.GameTheory.ShapleyValue.shapley_additive_characterization`, `MathlibExt.GameTheory.ShapleyValue.eq_shapleyFormula_of_additive_on_cohesive` | [ShapleyValueAxioms.lean](../../../MathlibExt/GameTheory/ShapleyValueAxioms.lean) |
| 7 | `MathlibExt.GameTheory.ShapleyValue.unanimity`, `MathlibExt.GameTheory.ShapleyValue.mobiusCoeff`, `MathlibExt.GameTheory.ShapleyValue.mobius_inversion`, `MathlibExt.GameTheory.ShapleyValue.game_expansion` | [ShapleyValue.lean](../../../MathlibExt/GameTheory/ShapleyValue.lean) |
| 8, 9 | `MathlibExt.GameTheory.ApproximateCore.IsBalancedWeights.total_le_weightedCost`, `MathlibExt.GameTheory.ApproximateCore.exists_costCore_iff`, `MathlibExt.GameTheory.ApproximateCore.no_costCore_iff_exists_certificate` | [CoreDualCertificate.lean](../../../MathlibExt/GameTheory/CoreDualCertificate.lean) |
| 9 | `MathlibExt.GameTheory.ApproximateCore.costCoreLP_optimum_attained`, `MathlibExt.GameTheory.ApproximateCore.exists_costShares_balancedWeights_total_eq` | [CoreLPOptimum.lean](../../../MathlibExt/GameTheory/CoreLPOptimum.lean) |
| 10, 11 | `MathlibExt.GameTheory.ShapleyValue.CoopGame.IsConvex`, `MathlibExt.GameTheory.ShapleyValue.CoopGame.isConvex_iff_isSupermodularOn`, `MathlibExt.GameTheory.ShapleyValue.CoopGame.worth_le_sum_marginalVector`, `MathlibExt.GameTheory.ShapleyValue.CoopGame.IsConvex.isCoreAllocation_marginalVector`, `MathlibExt.GameTheory.ShapleyValue.CoopGame.IsConvex.isCoreAllocation_shapleyFormula` | [ConvexGame.lean](../../../MathlibExt/GameTheory/ConvexGame.lean) |
| 12 | `MathlibExt.GameTheory.SimpleGame.IsSimple`, `MathlibExt.GameTheory.SimpleGame.IsVeto`, `MathlibExt.GameTheory.SimpleGame.IsPivotal`, `MathlibExt.GameTheory.SimpleGame.shapleyFormula_eq_card_pivotalOrders_div`, `MathlibExt.GameTheory.SimpleGame.shapleyFormula_pos_iff_exists_coalition`, `MathlibExt.GameTheory.SimpleGame.isCoreAllocation_iff_veto`, `MathlibExt.GameTheory.SimpleGame.exists_isCoreAllocation_iff` | [SimpleGame.lean](../../../MathlibExt/GameTheory/SimpleGame.lean) |
| 12, 14 | `MathlibExt.GameTheory.WeightedVoting.weightedGame`, `MathlibExt.GameTheory.WeightedVoting.isSimple_weightedGame_iff`, `MathlibExt.GameTheory.WeightedVoting.shapleyFormula_weightedGame`, `MathlibExt.GameTheory.WeightedVoting.shapleyFormula_weightedGame_pos_iff_exists_coalition`, `MathlibExt.GameTheory.WeightedVoting.isNullPlayer_weightedGame`, `MathlibExt.GameTheory.WeightedVoting.isVeto_weightedGame_iff` | [WeightedVoting.lean](../../../MathlibExt/GameTheory/WeightedVoting.lean) |
| 11, 13 | `MathlibExt.GameTheory.WeightedVotingExamples.shapleyFormula_vetoGame`, `MathlibExt.GameTheory.WeightedVotingExamples.isCoreAllocation_vetoGame_iff`, `MathlibExt.GameTheory.WeightedVotingExamples.not_isCoreAllocation_shapleyFormula_vetoGame`, `MathlibExt.GameTheory.WeightedVotingExamples.not_exists_isCoreAllocation_majorityGame`, and the other worked facts listed in Week 13 | [WeightedVotingExamples.lean](../../../MathlibExt/GameTheory/WeightedVotingExamples.lean) |
| 14 | `MetaMathlibExt.Complexity.NPComplete.ShapleyShubikVotingPower.shapleyShubikVotingPower_npComplete` (**ATLAS wanted**) | [ShapleyShubikVotingPowerWanted.lean](../../../WantedExt/Complexity/NPComplete/ShapleyShubikVotingPowerWanted.lean) |

The namespace `BondarevaShapleyWanted` is a historical name: `bondareva_shapley` in it is a proved theorem. The checked examples in [MathlibExtTest/GameTheory](../../../MathlibExtTest/GameTheory/) compile with the library: every module above except `BondarevaShapley.lean` and the wanted statement has a test file of the same name (with the suffix `Tests` for `Nucleolus` and `WeightedGraphGame`), and the lessons cite the examples that check their exercises. They are also models for checking an answer of your own in Lean.

## Out of scope

Games without transferable utility appear only in Weeks 2–3, as the setting in which the library states blocking. The nucleolus, stable sets, the bargaining set, bargaining solutions, fair division and approximate cores of hard combinatorial games are not taught. No approximation guarantee for computing the Shapley value is claimed anywhere in the course.
