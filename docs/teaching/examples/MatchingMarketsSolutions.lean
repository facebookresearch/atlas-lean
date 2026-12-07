/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.Matching.GaleShapley
import CSLibExt.Algorithms.Lean.Matching.LastProposalBound
import CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLatticeTests
import CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises
import CSLibExtTest.Algorithms.Lean.Matching.LatticeExercises
import CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises
import CSLibExtTest.Algorithms.Lean.Matching.ThreeApplicantTrace
import MathlibExt.Combinatorics.Digraph.CyclePacking
import MathlibExt.Combinatorics.Enumerative.ExtremalStableMatchings
import MathlibExt.Combinatorics.Enumerative.ExtremalStableMatchingsLowerBound
import MathlibExt.Combinatorics.Enumerative.PartialMatchingCount
import MathlibExt.GameTheory.Matching.CollegeAdmissions
import MathlibExt.GameTheory.Matching.Contracts.Choice
import MathlibExt.GameTheory.Matching.Contracts.Stability
import MathlibExt.GameTheory.Matching.HousingRoundGuarantees
import MathlibExt.GameTheory.Matching.IndividualRationality
import MathlibExt.GameTheory.Matching.ResponsiveRuralHospitals
import MathlibExt.GameTheory.Matching.RuralHospitals
import MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
import MathlibExt.GameTheory.Matching.StableMechanism
import MathlibExt.GameTheory.Matching.StableSizeBound
import MathlibExt.GameTheory.Matching.TopTradingCycles
import MathlibExtTest.Combinatorics.Digraph.CyclePackingExercises
import MathlibExtTest.GameTheory.Matching.ContractsExercises
import MathlibExtTest.GameTheory.Matching.ResponsiveRuralHospitals
import MathlibExtTest.GameTheory.Matching.SixHouseTrades
import MathlibExtTest.GameTheory.Matching.SortedAdmissionsRoster
import MathlibExtTest.GameTheory.Matching.StabilityAndSize
import MathlibExtTest.GameTheory.Matching.WeeksOneTwoSolutions

/-! # Matching markets: importing client for the exercise solutions
These declarations are the proofs linked under each numbered solution in the guide. -/

-- Exercise 1.1
#check MatchingMarketsWeeksOneTwo.w11_cases
#check MatchingMarketsWeeksOneTwo.w11_distinct
#check MatchingMarketsWeeksOneTwo.w11_ir

-- Exercise 1.2
#check MathlibExt.Combinatorics.PartialMatchingCount.natCard_pequiv_fin
#check MathlibExt.Combinatorics.PartialMatchingCount.natCard_pequiv_fin_two
#check MathlibExt.GameTheory.Matching.PartialAssignment.isIR_of_isCompleteList

-- Exercise 1.3
#check MathlibExt.GameTheory.Matching.PartialAssignment.isIR_iff_acceptable
#check MatchingMarketsWeeksOneTwo.w13_counterexample

-- Exercise 2.1
#check MatchingMarketsWeeksOneTwo.w2_blocks_Bx
#check MatchingMarketsWeeksOneTwo.w21_Ax
#check MatchingMarketsWeeksOneTwo.w21_Ay
#check MatchingMarketsWeeksOneTwo.w21_B

-- Exercise 2.2
#check MatchingMarketsWeeksOneTwo.w22

-- Exercise 2.3
#check MathlibExt.GameTheory.Matching.RuralHospitals.not_acceptable_at_both_of_single
#check MathlibExt.GameTheory.Matching.RuralHospitals.card_le_twice_of_isStable
#check MatchingMarketsObjective.cardinality_contrast

-- Exercise 3.1
#check MatchingMarketsThreeApplicantTrace.reverse_holders_and_counts

-- Exercise 3.2
#check Cslib.Algorithms.Lean.Matching.GaleShapley.sum_next_le_last_receiver
#check MatchingMarketsThreeApplicantTrace.three_proposals_two_applicants

-- Exercise 3.3
#check MatchingMarketsThreeApplicantTrace.provisional_vs_final
#check MatchingMarketsThreeApplicantTrace.holder_beats_offers
#check Cslib.Algorithms.Lean.Matching.GaleShapley.holder_propose
#check Cslib.Algorithms.Lean.Matching.GaleShapley.newHolder_cases

-- Exercise 4.1
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.proposal_counts
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.remaining_values

-- Exercise 4.2
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.isStable_iff
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.top_and_bottom
#check MathlibExt.GameTheory.Matching.RuralHospitals.isSome_of_isStableSingle_withSingleLast

-- Exercise 4.3
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.report_x_complete
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.report_y_complete
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.x_gains_by_truncation

-- Exercise 5.1
#check CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLattice.SC_sup_CS
#check CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLattice.SC_inf_CS
#check MathlibExt.GameTheory.Matching.StableMatchingDistribLattice.not_lt_sup_symm_left
#check MathlibExt.GameTheory.Matching.StableMatchingDistribLattice.not_lt_sup_symm_right

-- Exercise 5.2
#check MathlibExt.GameTheory.Matching.StableMatchingDistribLattice.stableMeet
#check MathlibExt.GameTheory.Matching.StableMatchingDistribLattice.inf_symm_apply
#check MathlibExt.GameTheory.Matching.StableMatchingDistribLattice.inf_apply_eq_or
#check MathlibExt.GameTheory.Matching.StableMatchingDistribLattice.not_lt_inf_apply_left
#check MathlibExt.GameTheory.Matching.StableMatchingDistribLattice.not_lt_inf_apply_right

-- Exercise 5.3
#check CSLibExtTest.Algorithms.Lean.Matching.LatticeExercises.not_isStable_μ₂
#check CSLibExtTest.Algorithms.Lean.Matching.LatticeExercises.not_injective_menJoinFun

-- Exercise 6.1
#check MatchingMarketsSortedRoster.priority_sorted_positions

-- Exercise 6.2
#check MathlibExt.GameTheory.Matching.CollegeAdmissions.stable_collapse

-- Exercise 6.3
#check MathlibExt.GameTheory.Matching.CollegeAdmissions.not_blocks_of_quota_zero
#check MathlibExt.GameTheory.Matching.CollegeAdmissions.stable_collapse
#check MatchingMarketsSortedRoster.unsorted_not_stable

-- Exercise 7.1
#check MatchingMarketsSlack.a_stable
#check MatchingMarketsSlack.b_stable
#check MatchingMarketsSlack.z_roster
#check MathlibExt.GameTheory.Matching.CollegeAdmissions.roster_eq_of_stable_of_lt

-- Exercise 7.2
#check MatchingMarketsSlack.slack_copy_status

-- Exercise 7.3
#check MathlibExt.GameTheory.Matching.CollegeAdmissions.roster_eq_of_stable_of_lt
#check MatchingMarketsSlack.full_rosters_differ

-- Exercise 8.1
#check CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises.applicant_proposing
#check CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises.program_proposing
#check CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises.program_proposing_after_misreport

-- Exercise 8.2
#check MathlibExt.GameTheory.Matching.StableMechanism.roth_isStable_iff
#check MathlibExt.GameTheory.Matching.StableMechanism.roth_isStable_manMisreport_iff

-- Exercise 8.3
#check CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises.w₁_gains
#check CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises.weak_pareto_direct

-- Exercise 9.1
#check MatchingMarketsSixHouses.own1_3
#check MatchingMarketsSixHouses.own1_4
#check MatchingMarketsSixHouses.own1_5
#check MatchingMarketsSixHouses.cycles1

-- Exercise 9.2
#check MathlibExt.GameTheory.Matching.HousingMarket.ttcRemaining_succ_ssubset
#check MathlibExt.GameTheory.Matching.HousingMarket.ttcRounds_le

-- Exercise 9.3
#check MathlibExt.GameTheory.Matching.HousingMarket.ttcAllocation_best_of_mem_topCycleAgents_zero
#check MatchingMarketsSixHouses.agent5_fifth_choice
#check MatchingMarketsSixHouses.pointer_into_cycle_leaves_later

-- Exercise 10.1
#check MatchingMarketsSixHouses.two_agent_summary
#check MatchingMarketsSixHouses.library_separation

-- Exercise 10.2
#check MatchingMarketsSixHouses.coalition_houses
#check MatchingMarketsSixHouses.coalition_no_weak_block

-- Exercise 10.3
#check MatchingMarketsSixHouses.agent5_not_h1_h2_h4_h5
#check MatchingMarketsSixHouses.agent5_always_h6

-- Exercise 11.1
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex11_1_table
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex11_1_conditions

-- Exercise 11.2
#check MathlibExt.GameTheory.Matching.Contracts.ChoiceFn.substitutes_iff_reject_mono
#check MathlibExt.GameTheory.Matching.Contracts.ChoiceFn.irc_of_substitutes_of_lad

-- Exercise 11.3
#check MathlibExt.GameTheory.Matching.Contracts.ChoiceFn.topQ_substitutes
#check MathlibExt.GameTheory.Matching.Contracts.ChoiceFn.topQ_lad
#check MathlibExt.GameTheory.Matching.Contracts.ChoiceFn.topQ_irc
#check MathlibExt.GameTheory.Matching.Contracts.ChoiceFn.topQ_zero
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex11_3b_table
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex11_3b

-- Exercise 12.1
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.fourContract_step_trace
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.fourContract_printed_order
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex12_1

-- Exercise 12.2
#check MathlibExt.GameTheory.Matching.Contracts.Market.stepHom

-- Exercise 12.3
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex12_3_blocked
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex12_3_not_ir
#check MathlibExtTest.GameTheory.Matching.ContractsExercises.ex12_3_stable

-- Exercise 13.1
#check MathlibExtTest.CyclePackingExercises.six_cycle_two_iff
#check MathlibExtTest.CyclePackingExercises.six_cycle_three_iff
#check MathlibExtTest.CyclePackingExercises.six_no_cycle_four
#check MathlibExtTest.CyclePackingExercises.six_cycle_five_iff
#check MathlibExtTest.CyclePackingExercises.six_no_cycle_six

-- Exercise 13.2
#check MathlibExt.Combinatorics.CyclePacking.maxCovered_mono
#check MathlibExt.Combinatorics.CyclePacking.maxCovered_le_card
#check MathlibExt.Combinatorics.CyclePacking.maxCovered_ne_one

-- Exercise 13.3
#check MathlibExtTest.CyclePackingExercises.six_cap2_optimum_subset
#check MathlibExtTest.CyclePackingExercises.not_nestedOptimalSelections

-- Exercise 14.1
#check CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises.isStable_iff
#check CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLattice.four_classification
#check CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLattice.four_stable_count

-- Exercise 14.2
#check MetaMathlibExt.StableMatchingSequences.maxStableMatchingCount_le_factorial
#check MetaMathlibExt.StableMatchingSequences.maxStableMatchingCount_one
#check MetaMathlibExt.StableMatchingSequences.maxStableMatchingCount_two

-- Exercise 14.3
#check MetaMathlibExt.StableMatchingSequences.two_pow_half_le_maxStableMatchingCount
#check MetaMathlibExt.StableMatchingSequences.two_pow_half_lt_maxStableMatchingCount_three
