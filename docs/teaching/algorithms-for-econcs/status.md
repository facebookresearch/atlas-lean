# Status of the Lean results the course uses

[Course page](README.md)

Audit pin: Atlas main at `39bc79506044a00eb2e6a91913b029a4ea64e956` (Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, CSLib `22b39634cb3dc80d829683ad1f65c5680b722309`).

## What each state means

- **At the pin.** The declaration is present at the audit pin.
- **Compiles on the pin plus listed sources.** The declaration is not at the pin. Its file, from
  the revision named below, builds with its dependencies and tests. The solutions that use it
  elaborate with at most `propext`, `Classical.choice` and `Quot.sound`. The table records the
  tested source revisions, not the current review or merge state of a pull request.
- **No Lean solution.** The claim is explained in the notes rather than asserted as a Lean
  theorem. The independent [worksheet](check_exercises.py) checks numerical examples; it does
  not prove a statement about complexity classes or an open problem.

The twelve algorithm PRs listed below and the foundations PR have since merged into `main`. The
labels above describe the historical audit, not patches a reader needs to apply to `main`.

The required `build` job compiles each of the three standalone lessons with
`lake env lean -DwarningAsError=true` after building the extension libraries. The Python worksheet
is not a CI step. See [the commands for running them](unit-5-capstone-and-frontier.md#the-minimal-client).

## Sources: components that compile on the pin

| Source | Head | Modules (each with its test module) |
|---|---|---|
| #19025 | `145ee0eab175d98d694e8c6115a9fc901469f2ac` | `CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackBinarySize` |
| #19026 | `1690334cef4071a496e2ed6b2a9fcf21b220c398` | `CSLibExt.Computability.Complexity.Karp.SubsetSumDynamicProgramming` |
| #19085 | `e5188f224d9edfa04911f793f63e17a026aa89aa` | test module `CSLibExtTest.Algorithms.Lean.Approximation.ObjectiveGuarantees` only |
| #19139 | `8ebf10f85e30ad04f3c4a4b6e8410b2683cc8ffc` | `CSLibExt.Algorithms.Lean.Approximation.GreedySetPacking` |
| #19275 | `9b0f64269cd16d0127670dda0ffc771aa683782e` | `CSLibExt.Algorithms.Lean.Approximation.GreedySetPackingSingletons` (needs #19139) |
| #19182 | `4d283bb2d34b95cd4f324daa56bc20cbc1d5acd7` | `CSLibExt.Algorithms.Lean.Approximation.KnapsackDensity` |
| #19197 | `9d8512fecee84478b7eafdb8054164159736547d` | `CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalf` (needs #19182) |
| #19280 | `cebe4877350a8bcc48dc098df84cf7132295a854` | `CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalfTight` (needs #19197) |
| #19210 | `c0b919c0ccc603fd28d618e8f683c8fcbf1dc0f7` | `CSLibExt.Algorithms.Lean.Approximation.MaxCutConditional`, `MaxCutConditionalBridge` |
| #19211 | `51afd5f2689d21e1a9a324e94b95178c90b78611` | `MathlibExt.Probability.Combinatorics.FairRandomSubset`; `CSLibExt.Algorithms.Lean.Approximation.MaxCutConditionalProbability` (needs #19210) |
| #19303 | `b7a54afe5283bf53abcb39704c142fd1fb67ab0f` | `CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackProfitDP`; also exposes shared prefix and total-value/weight lemmas in the existing `Knapsack` module |
| #19305 | `e612fd9f9801183ae6108a52b8e7b3bcdc6c6c1a` | `CSLibExt.Algorithms.Lean.Approximation.KnapsackFPTAS` (needs #19303) |

Foundations exercises: #19352 (`06ff53ea583eb2cdfda3f44044886459128c341e`); the seven matching test modules and the standalone
foundations lesson are separate from the twelve algorithm revisions above.

## Library declarations by week

| Week | At the pin | Compiles on the pin plus listed sources |
|---|---|---|
| 1 | `MetaMathlibExt.BitstringEncoding.delimit`, `length_delimit`; `Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le`; `MetaMathlibExt.BinaryNatEncoding.length_encodeNat`; `Nat.size_pow`; `Computability.unary_decode_encode_nat`; `List.length_replicate` | — |
| 2 | `MetaMathlibExt.ComplexityTheory.IsPolyTime`, `P`, `NP`; `Cslib.TimeMComplexity.exists_decidesInDeclaredPolyTime`; `Cslib.Complexity.Karp.SSVerify.ssCheck`, `ssCheck_encode`, `exists_pick`, `pick_sublist`, `subsetSumDec_iff`, `decodeSS_eq_some`; `Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum_optimal` | — |
| 3 | `Cslib.Complexity.Karp.encodeSS`, `subsetSumDec`, `subsetSumDec_mem_NP`, `vertexCoverDec_polyManyOneRed_subsetSumDec`, `subsetSumDec_npComplete`; `SSVerify.length_le_flatMap` | `Cslib.Complexity.Karp.subsetSumDP`, `subsetSumDP_encodeSS`, `subsetSumDP_eq_subsetSumDec`, `subsetSumDP_npComplete` |
| 4 | `Cslib.Algorithms.Lean.TimeM.Knapsack.solve_correct`, `solve_time`; `Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum_time_le_numeric`, `exactSubsetSum_time_ge_powers_of_two` | `Cslib.Algorithms.Lean.TimeM.Knapsack.encodeInstance`, `decode_encodeInstance`, `length_encodeInstance_unit_pow`, `solve_time_unit_pow`, `not_polynomiallyBounded_solve_time_unit_pow`, `not_polynomiallyBounded_solve_time` |
| 5 | `Cslib.Algorithms.Lean.TimeM.approxVertexCover_two_approximation`, `approxVertexCover_matching`, `approxVertexCover_time`, `vertexCoverScan` | — |
| 6 | — | `Cslib.Algorithms.Lean.Approximation.GreedySetPacking.greedyPacking`, `isPacking_greedyPacking`, `exists_charge_greedyPacking`, `sq_sum_le_sum_card_mul_sq_sum_greedyPacking` (bound by the total size of the competing bundles), `sq_sum_le_card_mul_sq_sum_greedyPacking`, `sum_le_sqrt_card_mul_sum_greedyPacking`, `sum_le_sqrt_card_mul_sum_greedyPacking_rat`; `sum_le_sum_greedyPacking_of_card_eq_one`, `isGreatest_sum_greedyPacking_of_card_eq_one`, `sum_le_sum_greedyPacking_singleton` |
| 7 | — | `Cslib.Algorithms.Lean.TimeM.Knapsack.fracGreedy`, `fracGreedy_feasible`, `fracGreedy_optimal` (zero mass on discarded items), `fracGreedy_optimal_of_forall_le` (every item fits), `totalValue_le_fracValue_fracGreedy` |
| 8 | — | `Cslib.Algorithms.Lean.TimeM.Knapsack.greedyPrefix`, `bestSingleton`, `densityHalf`, `densityHalf_feasible`, `densityHalf_approx`, `solve_value_le_two_mul_densityHalf` (positive weights; feasibility does not need positivity), `greedyPrefix_loss`; `tightItems`, `densityHalf_tightItems`, `solve_tightItems`, `tendsto_densityHalf_div_solve_tightItems` (output/optimum tends to `1/2`), `densityHalf_no_better_factor`, `two_mul_greedyPrefix_lt_solve` |
| 9 | — | `Cslib.Algorithms.Lean.TimeM.Knapsack.ProfitDP.minWeight`, `minWeight_sound`, `minWeight_complete`, `walk_correct`, `solve`, `solve_correct`, `solveCore_time_le`, `solve_time_le`, `le_wordBound` (instance quantities), `RunWithin`, `recon_split`, `solveCore_run_bounds` (computed table, scan and reconstruction; local indices, not flat addresses) |
| 10 | `Cslib.Algorithms.Lean.TimeM.Knapsack.optVal_le_add_of_scaledOpt`, `knapsack_scaling_loss` | `Cslib.Algorithms.Lean.TimeM.Knapsack.FPTAS.approx`, `scaledProfit_eq_floor`, `scaledProfit_error`, `fitMax_le_optVal`, `approx_additive`, `approx_correct`, `approx_optVal`, `sum_scaledProfit_le`, `approx_time_le_profit`, `approx_time_le_cubic` (at most `106 n³/ε + 1`, `n` the input list length, `0 < ε ≤ 1`), `encodeInput`, `decode_encodeInput`, `length_encodeInput`, `approx_operands_lt` (rounding operands), `approx_run_width_lt` (intermediate maxima and the solver on the rounded arrays), `approx_time_le_length` (at most `106 L³/ε + 1`) |
| 11 | `Cslib.Algorithms.Lean.MaxCut.cutsEdge`, `cutCount`, `sum_cutCount`; `MeasureTheory.integral_finsetSum` | `Cslib.Algorithms.Lean.MaxCut.cutWeight`, `totalWeight`, `maxCutWeight`, `avg_cutWeight`, `integral_cutWeight_fairLaw`, `integral_cutWeight_of_pairwise`, `integral_cutWeight_const`; `MathlibExt.Probability.Combinatorics.RandomSubset.fairLaw`, `fairLaw_eq_uniformOn`, `iIndepFun_fairLaw`, `fairLaw_real_eval_eq_true` |
| 12 | `MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le` | `Cslib.Algorithms.Lean.MaxCut.exists_le_condAvg`, `condAvg_none`, `measureReal_abs_avg_cutWeight_sub_ge_le`, `measureReal_fairRuns_forall_cutWeight_le_le` |
| 13 | — | `Cslib.Algorithms.Lean.MaxCut.condAvg_split`, `cutScore_eq_condAvg`, `cutScore_eq_integral_cond`, `condAvg_eq_integral_cond`, `fairLaw_real_completions_pos`, `fixedNeighborWeight`, `condStep_cutScore`, `condStep_cutScore_one`, `conditionalCut`, `CutCertificate.check`, `check_conditionalCut`, `maxCutWeight_le_two_mul_conditionalCut` |
| 14 | `CSLibExt.Algorithms.Approximation.MaxSat.clauseSatProb_eq_sum_assignments`, `clauseSatProb_half`, `roundingFactor_mul_le_clauseSatProb`, `three_halves_le_johnson_add_roundingFactor`, `three_quarters_le_max_expectedWeight`, `three_quarters_le_max_expectedWeight_of_optimal`, `lpFeasible_of_assignment` | — |
| 15 | `Cslib.Complexity.P_subset_NP`, `Cslib.Complexity.NPHard.NP_subset_P`, `Cslib.Complexity.NPComplete.P_eq_NP` | as weeks 3, 7–10, 11 and 13 |

## Checked solutions by week

`F.` denotes a theorem of [the foundations lesson](../examples/EconCSFoundations.lean)
(`AtlasTeaching.EconCSFoundations`). `E.` denotes a theorem of [the cross-topic exercises](../examples/EconCSExercises.lean)
(`AtlasTeaching.EconCS.Exercises`); `K.` denotes [the executable capstones](../examples/EconCSCapstones.lean)
(`AtlasTeaching.EconCS.Capstones`). Other rows cite the library or its matching tests directly:
a worked example does not need a second copy of an existing proof.

| Week | Item | Solution |
|---|---|---|
| 1 | worked proof | `BinaryNatEncoding.length_encodeNat` and `Nat.size_pow`, `F.framed_length`, `F.describe_vs_run` |
| 1 | ex. 1 | `F.decode_eight`, `F.empty_two_descriptions`; `E.run_word_eight` parses the complete ten-bit description and expands it to eight ones. |
| 1 | ex. 2 | `F.both_directions` (4 > 1 and 12 < 16); `F.incompressible` (every decoder from shorter words, partial allowed, `L = 0` included), `F.few_compress` (fewer than `2^(L+1−c)` words compress by `c` bits), via `F.card_describable_le`, `F.card_shortWord`, `F.sum_range_two_pow` |
| 1 | ex. 3 | `E.explicit_run_not_poly_in_description` |
| 2 | worked proof | `E.mask_iff_sparse_hits` (some accepting mask of arbitrary length iff the sparse solver reaches the target); `E.week2_dp_iff_exactSubsetSum` (equivalence with the encoded recognizer). |
| 2 | notes | [TimeMComplexityTests](../../../CSLibExtTest/Computability/TimeMComplexityTests.lean); specialize the zero-cost construction to the language (declared cost exactly `0` on every input), `SSVerify.subsetSumDec_iff` |
| 2 | ex. 1 | `E.two_threes_wire_masks` proves the literal 17-bit encoding and the results for the three masks `11`, `10` and `1`. |
| 2 | ex. 2 | [SubsetSumVerifyTests](../../../CSLibExtTest/Computability/Complexity/Karp/SubsetSumVerifyTests.lean) (every mask on `[3]` at target 6) |
| 2 | ex. 3 | [SubsetSumVerifyTests](../../../CSLibExtTest/Computability/Complexity/Karp/SubsetSumVerifyTests.lean) (arbitrary mask length) (arbitrary word) |
| 3 | notes | `vertexCoverDec_polyManyOneRed_subsetSumDec`, [SubsetSumVerifyTests](../../../CSLibExtTest/Computability/Complexity/Karp/SubsetSumVerifyTests.lean) (failed decode implies rejection); `E.week3_dp_iff_mask` |
| 3 | worked proof | [SubsetSumCompleteTests](../../../CSLibExtTest/Computability/Complexity/Karp/SubsetSumCompleteTests.lean) (`subsetSumDec ∈ P → NP ⊆ P`) (the conditional that the theorem does give) |
| 3 | ex. 1 | `E.classify_subset_sum_words` checks all eight exercise words with the actual recognizer, including the noncanonical numeral and the dangling marker. |
| 3 | ex. 2 | `E.sparse_time_not_poly_in_word` rules out a polynomial bound on the measured events of this sparse solver along the encoded family. This is not a lower bound for the language. |
| 3 | ex. 3 | [SubsetSumVerifyTests](../../../CSLibExtTest/Computability/Complexity/Karp/SubsetSumVerifyTests.lean) (mask-length bound) |
| 4 | worked proof | `length_encodeInstance_unit_pow`, `solve_time_unit_pow`, `not_polynomiallyBounded_solve_time_unit_pow` |
| 4 | notes | `solve_correct` and `K.caseA`, `exactSubsetSum_time_le_numeric`, `exactSubsetSum_time_ge_powers_of_two`, [SubsetSumVerifyTests](../../../CSLibExtTest/Computability/Complexity/Karp/SubsetSumVerifyTests.lean) (33 bits at `n = 4`), `E.length_encodeSS_powers` (`n² + 4n + 1` bits for every `n`), `E.sparse_time_not_poly_in_word` |
| 4 | ex. 1 | [KnapsackBinarySize](../../../CSLibExtTest/Algorithms/Lean/DynamicProgramming/KnapsackBinarySize.lean) (item of weight 0), [KnapsackTests](../../../CSLibExtTest/Algorithms/Lean/DynamicProgramming/KnapsackTests.lean) (value 11, 40 events) |
| 4 | ex. 2 | `length_encodeInstance_unit_pow`, `solve_time_unit_pow`, `not_polynomiallyBounded_solve_time_unit_pow` |
| 4 | ex. 3 | `E.solve_ticks_of_bounded_capacity` (`L(L^c + 2)`) |
| 5 | worked proof | `approxVertexCover_matching`, `approxVertexCover_two_approximation` and `approxVertexCover_time` for an edge list presenting the graph; the scan count is separate from the cardinality guarantee. |
| 5 | ex. 1 | `E.week5_path_both_orders`, `E.week5_triangle`, `E.week5_empty` (outputs, scan counts and minimum cover sizes); the one-edge case is in #19085. |
| 5 | ex. 2 | `E.week5_disjoint_pairs_any_order` (every permutation of the `m` disjoint edges on exactly `2m` vertices; the scan covers every vertex, so its complement in the graph is empty, the minimum cover has size `m`, and the even endpoints are independent). |
| 5 | ex. 3 | `F.ge_mul_zero` |
| 6 | worked proof | library `sq_sum_le_sum_card_mul_sq_sum_greedyPacking` and `sum_le_sqrt_card_mul_sum_greedyPacking` (above) |
| 6 | ex. 1 | `E.week6_union_greedy`, `E.week6_union_opt`, `E.week6_union_tie`, `E.week6_union_near_sqrt_two`, `E.week6_union_ratio_tendsto`, `E.week6_sqrt_two_tight`; `E.week6_tie` is the separate four-good equality example. |
| 6 | ex. 2 | `E.week6_per_good_loses`, `E.week6_rankings_differ`; `E.week6_disjoint_all_accepted` for arbitrary rankings on disjoint inputs and `E.week6_disjoint_optimal` for nonnegative values. |
| 6 | ex. 3 | [GreedySetPackingSingletonsTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/GreedySetPackingSingletonsTests.lean); library `sum_le_sum_greedyPacking_of_card_eq_one` |
| 7 | worked proof | `fracGreedy_optimal` (over retained items) |
| 7 | ex. 1 | [KnapsackDensityTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/KnapsackDensityTests.lean) and `K.caseA`; `E.week7_no_break` and `E.week7_equal_pair` check the remaining exact fills and optimum values. |
| 7 | ex. 2 | `E.week7_discard_matters` (retained optimum 0); `E.week7_unrestricted_optimum` (unrestricted fractional optimum 8). |
| 7 | ex. 3 | `E.week7_equal_density` |
| 8 | worked proof | `densityHalf_approx` |
| 8 | ex. 1 | `K.caseA`; [KnapsackDensityHalfTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/KnapsackDensityHalfTests.lean) |
| 8 | ex. 2 | `greedyPrefix_loss`, `two_mul_greedyPrefix_lt_solve` (strict loss first at `W = 5`); `E.week8_overweight_first`, `E.week8_overweight_first_variant` (unfiltered prefix 0, best fitting singleton 1, optimum 4). |
| 8 | ex. 3 | `densityHalf_tightItems`, `solve_tightItems` (every `n ≥ 1`), `tendsto_densityHalf_div_solve_tightItems` (output/optimum tends to `1/2`), `densityHalf_no_better_factor` |
| 9 | worked proof, cost | library `ProfitDP.solve_correct`, `ProfitDP.walk_correct`, `ProfitDP.solve_time_le`, `ProfitDP.solveCore_run_bounds`; `K.caseA` with `ProfitDP.solve_time_le` in [KnapsackProfitDPTests](../../../CSLibExtTest/Algorithms/Lean/DynamicProgramming/KnapsackProfitDPTests.lean) (value 6, at most 762 instructions) |
| 9 | ex. 1 | `lastRow_unreachable_between_reachable`, `solve_takes_both_when_both_fit` in [KnapsackProfitDPTests](../../../CSLibExtTest/Algorithms/Lean/DynamicProgramming/KnapsackProfitDPTests.lean), `solve_one_copy_when_one_fits` |
| 9 | ex. 2 | `E.week9_ex2` |
| 9 | ex. 3 | `solve_value_le_optVal` in [KnapsackProfitDPTests](../../../CSLibExtTest/Algorithms/Lean/DynamicProgramming/KnapsackProfitDPTests.lean) |
| 10 | worked proof, cost | Quality: `FPTAS.approx_correct`, `FPTAS.approx_optVal`. Size and time: `FPTAS.sum_scaledProfit_le`, `FPTAS.approx_operands_lt`, `FPTAS.approx_run_width_lt`, `FPTAS.approx_time_le_length`. Case A: `K.halfWord_encoding`, `K.caseA`; `E.week10_filter_count` compares the two item-count conventions. |
| 10 | ex. 1 | `fiveItems_rounded_profits`, `fiveItems_approx_loses_eight`, `fiveItems_loss_le_eps_opt` in [KnapsackFPTASTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/KnapsackFPTASTests.lean) |
| 10 | ex. 2 | `natural_floor_divisor_loses_everything`, `scale_below_one_enlarges_profits`, `largest_value_over_unfit_items_rounds_to_zero`, `rounding_keeps_capacity_cost` |
| 10 | ex. 3 | Quality: `natural_divisor_guarantee` in [KnapsackFPTASTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/KnapsackFPTASTests.lean), assuming rounded optimality. Size: `E.week10_nat_profit_sum_le`, `E.week10_nat_table_shape`, `E.week10_nat_cells_le` and `E.week10_nat_cells_le_cubic`. `E.week10_nat_five` checks the actual example. These count cells, not execution time. |
| 11 | worked proof | `fairLaw_eq_uniformOn`, `iIndepFun_fairLaw`, `fairLaw_real_eval_eq_true`, `integral_cutWeight_fairLaw` |
| 11 | ex. 1 | `E.week11_triangle_outcomes` (all eight assignments), `E.week11_edgeless_mean`; [MaxCutTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutTests.lean) and [MaxCutConditionalTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutConditionalTests.lean) give the aggregate and optimum checks. |
| 11 | ex. 2 | `integral_cutWeight_const` and the fair-marginal, dependent endpoint counterexample in [MaxCutConditionalProbabilityTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutConditionalProbabilityTests.lean). |
| 11 | ex. 3 | [MaxCutTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutTests.lean) (general average when the graph has a vertex) |
| 12 | worked proof | `F.exists_pos_mean_le` (every finite law); `exists_le_condAvg`, `condAvg_none` (uniform law on cuts) |
| 12 | ex. 1 | [HoeffdingBounded](../../../MathlibExtTest/Probability/HoeffdingBounded.lean) checks `2/e < 1`; `E.hoeffding_bound_lt_one_iff` gives the general strict threshold and `E.week12_triangle_empty` checks the exact probability. |
| 12 | ex. 2 | `measureReal_copies_deviation` and the rejecting independent-copy bound in [MaxCutConditionalProbabilityTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutConditionalProbabilityTests.lean), `F.rare_atom_uniform`, `F.rare_atom` |
| 12 | ex. 3 | `measureReal_fairRuns_forall_cutWeight_le_le`; `E.week12_triangle_runs` (exactly `(1/4)^k`, including `k = 0`); `E.week12_zero_total` for zero total weight and at least one run. |
| 13 | notes | `cutScore_eq_integral_cond` |
| 13 | worked proof | `check_conditionalCut`, `maxCutWeight_le_two_mul_conditionalCut` (order covers all vertices) |
| 13 | ex. 1 | [MaxCutConditionalTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutConditionalTests.lean) (scores along the run), [MaxCutTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutTests.lean) (triangle optimum 2), [MaxCutConditionalTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutConditionalTests.lean) (four-vertex path) |
| 13 | ex. 2 | `E.week13_edges_pairwise_independent`, `E.week13_edges_not_independent`: the indicators are pairwise independent as random variables, but all three are never cut. `E.week13_not_jointly_independent` gives the counts. |
| 13 | ex. 3 | `condStep_cutScore`, `condStep_cutScore_one` |
| 14 | worked proof | library `three_quarters_le_max_expectedWeight`; [MaxSatRoundingTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxSatRoundingTests.lean) (feasible optimal LP point) |
| 14 | ex. 1 | `E.week14_fair_two_positive` for the actual positive literals (probability `3/4`); [MaxSatRoundingTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxSatRoundingTests.lean) for the first three rounding factors; #19085 for `7/16` under Bernoulli(1/4). |
| 14 | ex. 2 | [MaxSatRoundingTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxSatRoundingTests.lean) (three literals: `19/27 < 3/4`) (a), the same test gives zero satisfied weight with probability `8/27` (b); #19085: the unit clause scoring 0 on the false draw (b), `x₀ ∨ x₀` equivalent to `x₀` and satisfied with probability `1/2` (c) |
| 14 | ex. 3 | [MaxSatRoundingTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxSatRoundingTests.lean) (`α+β = 3/2`) |
| 15 | case A | `K.halfWord_encoding` and `K.caseA` (54 and 65 bits; five methods and original-index witnesses) |
| 15 | case B | `F.triangleWord_eq` (input word, 8 bits); `K.caseB`; tight variant [MaxCutConditionalTests](../../../CSLibExtTest/Algorithms/Lean/Approximation/MaxCutConditionalTests.lean) (one weighted edge) |
| 15 | checked exercise | `Cslib.Complexity.P_subset_NP`; [SubsetSumCompleteTests](../../../CSLibExtTest/Computability/Complexity/Karp/SubsetSumCompleteTests.lean) proves the implications from `subsetSumDec ∈ P` to `NP ⊆ P` and `P = NP`. The #19026 tests apply `NPComplete.P_eq_NP` to the executable recognizer. |

## Items without a Lean solution

Week 2 discusses why a verifier is not a solver. Week 3 explains why NP-completeness does not settle membership in P and why the direction of a reduction matters. The direction of the actual reduction is proved by `vertexCoverDec_polyManyOneRed_subsetSumDec`; the sparse solver’s encoded event bound is proved separately above. Membership of unary SUBSET-SUM in P is a known background result stated without a machine proof here. The dated Week 15 frontier is discussion, not an exercise claiming to resolve P versus NP.

## Not used

The mechanism, payments and incentive property of [AGN] Theorem 11.8 are outside the course. The
MAX SAT derandomization of [WS] §5.2 is separate work and is not duplicated here. An external
knapsack-auction development that assumes fractional optimality as a hypothesis does not
discharge week 7 or week 8.
