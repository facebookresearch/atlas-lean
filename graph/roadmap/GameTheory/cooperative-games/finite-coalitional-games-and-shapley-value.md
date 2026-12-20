# Finite coalitional games and the Shapley value

A coalition can object to a division of worth; a player can also ask what their arrival contributed. The **core** answers the first question and the **Shapley value** the second. Follow these fourteen stops to learn when the two answers agree. Throughout, players can transfer worth among themselves and the empty coalition is worth zero.

## Weeks 1–3: Can a coalition improve on its allocation?

### Week 1. Worth

Start with a [transferable-utility game](shapley-value/coop-game.md). Give two players standalone worths $3$ and $-1$, and the pair worth $2$. The game is additive, but adding the second player lowers worth. Normalization does not imply monotonicity.
### Week 2. Divisions and imputations

Divide the grand worth exactly, then impose the singleton guarantees. Compare [imputations and preimputations](nucleolus-and-ntu-games/imputations-subset-preimputations.md): in the first game $(2,0)$ is efficient but fails the first player's guarantee.
### Week 3. Blocking and the core

A nonempty coalition can make every member strictly better off precisely when its worth exceeds their total allocation. Use [blocking](nucleolus-and-ntu-games/blocks-to-ntugame-iff.md) to derive the [core inequalities](bondareva-shapley-theorem/is-core-allocation-iff-sum-le.md). Equality is not a block.

## Weeks 4–7: What does one arrival contribute?

### Week 4. One order

Return to worths from week 1. List the players in arrival order and give each the difference between the worths just after and just before arrival. The [prefix sums](https://github.com/facebookresearch/atlas-lean/blob/main/library/MathlibExt/GameTheory/ShapleyRandomOrder.lean) telescope to the grand worth, even if a contribution is negative.
### Week 5. All orders

For a player outside a fixed set of $s$ predecessors, count the $s!(n-1-s)!$ orders that put exactly that set first and the player next. This gives the [subset weights](shapley-value/shapley-weight.md) and explains why the [random-order and subset formulas agree](cross-monotonic-cost-sharing/subset-weight-and-random-order-formulas-for-the-shapley-value-agree.md).
### Week 6. Axioms

Test [efficiency](shapley-value/is-efficient.md), [symmetry](shapley-value/is-symmetric.md) and the [null-player axiom](shapley-value/satisfies-null-player-axiom.md) on the value from week 5. A null player contributes zero everywhere; a dummy contributes their standalone worth everywhere, which need not be zero.
### Week 7. Uniqueness

In a nonempty unanimity coalition $T$, only its members share the unit and each gets $1/|T|$. Use the [unanimity-basis characterization](shapley-value/shapley-characterization.md) to recover the value on a general game on a fixed finite player set. Distinguish the linear characterization from the [version assuming additivity](https://github.com/facebookresearch/atlas-lean/blob/main/library/MathlibExt/GameTheory/ShapleyValueAxioms.lean).

## Weeks 8–11: When does the value belong to the core?

### Week 8. Balanced families

Revisit week 3. Weight coalitions so that each player's total coverage is one. [Balancedness](bondareva-shapley-theorem/is-balanced.md) tests fractional covers; [cohesion](https://github.com/facebookresearch/atlas-lean/blob/main/library/MathlibExt/GameTheory/CohesiveBalancedWeights.lean) tests partitions. Three pairs with weight $1/2$ each cover three players but are not a partition.
### Week 9. Dual certificates

The [Bondareva–Shapley theorem](bondareva-shapley-theorem/bondareva-shapley.md) turns a violating balanced family into a certificate of an empty core. Check the sign when moving from worth to [cost sharing](approximate-cores/bondareva-shapley-characterization-of-the-core.md): a coalition must receive *at least* its worth but pay *at most* its standalone cost.
### Week 10. Convex games

Combine the core inequalities of week 3 with the orders of week 4. Under [increasing marginal contributions](https://github.com/facebookresearch/atlas-lean/blob/main/library/MathlibExt/GameTheory/ConvexGame.lean), each coalition gets at least its worth in every order's marginal vector. This does not require all marginal contributions to be positive.
### Week 11. The average and its limits

Average week 10's vectors inside the core. Contrast this guarantee with a [facility-cost game](approximate-cores/the-shapley-value-can-lie-outside-a-nonempty-core.md): the core is nonempty, yet two players together are charged $25/6$ for a service they can buy for $4$. For an edge-weight representation, compare the [half-degree and cut criteria](solution-concepts-of-graph-games.md).

## Weeks 12–14: Who has voting power, and what does it cost to compute?

### Week 12. Pivots

In a weighted vote with a positive, attainable quota, each order has one voter whose arrival first reaches quota. A voter’s share is the fraction of orders in which that voter is [pivotal](https://github.com/facebookresearch/atlas-lean/blob/main/library/MathlibExt/GameTheory/UniquePivot.lean). In $[4;2,2,1]$, the voter of weight one can never turn a losing coalition into a winning one.
### Week 13. Two committees

Apply weeks 3, 5, 8 and 12 to the [three-player voting examples](https://github.com/facebookresearch/atlas-lean/blob/main/library/MathlibExt/GameTheory/WeightedVotingExamples.lean). In $[3;2,1,1]$ the six orders give pivot counts $(4,1,1)$; the only core allocation is $(1,0,0)$, so a winning pair blocks the Shapley division. In $[2;1,1,1]$ each voter has power $1/3$, but the half-weighted pairs from week 8 certify an empty core: their weighted worth is $3/2>1$.
### Week 14. Representation changes the computation

Compare an [explicit worth table](https://github.com/facebookresearch/atlas-lean/blob/main/library/CSLibExt/Algorithms/Lean/CoalitionalGames/TableShapley.lean) with an [oracle](https://github.com/facebookresearch/atlas-lean/blob/main/library/CSLibExt/Algorithms/Lean/CoalitionalGames/ValueQueryLowerBound.lean): for arbitrary signed normalized worths, deterministic exact computation of one player's share must query every nonempty coalition. For binary voting weights, compare a [subset-sum algorithm](../../ComputerScience/dynamic-programming/subset-sum/exact-subset-sum.md) with the [positive-power decision problem](../../TheoryOfComputation/np-completeness/number-and-packing-problems/shapley-shubik-voting-power/README.md). A bound in the numeric quota is not a polynomial bound in its bit length. Matsui and Matsui's SS1 NP-completeness theorem and [correctness of a particular encoding and reduction](https://github.com/facebookresearch/atlas-lean/blob/main/library/CSLibExt/Algorithms/Lean/CoalitionalGames/SS1Complexity.lean) are distinct claims.

## Reading

- Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (1994), §§13.1–13.3 and 14.4: blocking, balancedness and the value.
- L. S. Shapley, “A Value for n-Person Games” (1953); L. S. Shapley and M. Shubik, “A Method for Evaluating the Distribution of Power in a Committee System” (1954): the value and its voting interpretation.
- Kamal Jain and Mohammad Mahdian, “Cost Sharing,” in *Algorithmic Game Theory* (2007), §§15.2.1 and 15.6.1: core inequalities and marginal costs.
- Xiaotie Deng and Christos H. Papadimitriou, “On the Complexity of Cooperative Solution Concepts” (1994), §1; Yasuko Matsui and Tomomi Matsui, “NP-completeness for calculating power indices of weighted majority games” (2001), §4, Theorem 3: graph representations and the voting decision problem.
