/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.Matching.StableSizeBound
import CSLibExt.Algorithms.Lean.Matching.LastProposalBound
import MathlibExt.GameTheory.Matching.UniqueTradingCycleCore
import MathlibExt.GameTheory.Matching.Contracts.Incentives
import MathlibExt.GameTheory.Matching.Contracts.Admissions
import CSLibExtTest.Algorithms.Lean.Matching.ThreeApplicantTrace
import MathlibExtTest.GameTheory.Matching.SortedAdmissionsRoster
import MathlibExt.GameTheory.Matching.Contracts.AdmissionsIncentives
import MathlibExtTest.GameTheory.Matching.SixHouseTrades
import MathlibExtTest.GameTheory.Matching.ResidentTruthfulness
import CSLibExtTest.Algorithms.Lean.Matching.OpposingPriorities
import MathlibExtTest.GameTheory.Matching.ResponsiveRuralHospitals
import MathlibExtTest.GameTheory.Matching.TradingCycleCore
import MathlibExtTest.Combinatorics.Digraph.CyclePacking
import MathlibExt.GameTheory.Matching.TradingCycleStrategyproof
import CSLibExt.Algorithms.Lean.Matching.GaleShapleyLattice
import MathlibExt.GameTheory.Matching.Contracts.Stability
import MathlibExt.GameTheory.Matching.Contracts.RuralHospitals
import MathlibExt.GameTheory.Matching.ProposalIterations
import MathlibExt.GameTheory.Matching.ResidentDeferredAcceptance
import MathlibExt.GameTheory.Matching.ResponsiveRuralHospitals
import MathlibExt.GameTheory.Matching.CollegeOptimal
import MathlibExt.GameTheory.Matching.TradingCycleCore
import CSLibExt.Algorithms.Lean.Matching.DeferredAcceptanceIncentives
import MathlibExt.Combinatorics.Enumerative.ExtremalStableMatchings

open MatchingMarketsCheckpoint
open Cslib.Algorithms.Lean.Matching.GaleShapley
#eval (List.finRange 2).map (gsMatching applicants programs)
#eval (List.finRange 2).map (gsMatching programs applicants).symm
example : gsMatching applicants programs = straight := applicant_proposing
example : (gsMatching programs applicants).symm = crossed := program_proposing
#print axioms MatchingMarketsCheckpoint.inversion_matters
#print axioms MatchingMarketsCheckpoint.no_blocking_pairs
#print axioms MatchingMarketsCheckpoint.feasible_classification
open MathlibExt.GameTheory.Matching.CollegeAdmissions
#print axioms isSome_assign_iff_of_stable
#print axioms roster_card_eq_of_stable
#print axioms roster_eq_of_stable_of_lt
#print axioms exists_collegeOptimal_stable
#print axioms residentDA_stable
#print axioms residentDA_optimal
#print axioms MathlibExt.GameTheory.Matching.RuralHospitals.iterate_proposalStep_eq_proposals
#print axioms MathlibExt.GameTheory.Matching.HousingMarket.ttcAllocation_mem_strictCore
#print axioms MathlibExt.GameTheory.Matching.HousingMarket.ttcAllocation_mem_weakCore
#print axioms orderDAMechanism_truthful
open MathlibExt.GameTheory.Matching.StableMechanism in
#print axioms not_exists_all_sizes_stable_strategyproof
#print axioms MetaMathlibExt.StableMatchingSequences.maxStableMatchingCount_le_factorial
#print axioms MetaMathlibExt.StableMatchingSequences.maxStableMatchingCount_two
#print axioms MathlibExt.GameTheory.Matching.HousingMarket.ttcAllocation_strategyproof
#print axioms MathlibExt.GameTheory.Matching.Contracts.Market.isStable_doctorOptimal
#print axioms MathlibExt.GameTheory.Matching.Contracts.Market.doctorOptimal_spec
#print axioms top_eq_gsMatching
#print axioms bot_eq_gsMatching_symm

open MatchingMarketsSlack in
example (v : Assignment (Fin 3) (Fin 3) q) (hv : IsStable sp cp v) : roster v.assign 2 = {2} :=
  (roster_eq_of_stable_of_lt a_stable hv z_below_quota).symm.trans z_roster
example : MatchingMarketsHousing.market.ttcAssign = ![0,2,1] := MatchingMarketsHousing.actual_trades
open MathlibExt.Combinatorics.CyclePacking MathlibExtTest.CyclePacking in
example : maxCovered triangle 2 = 0 ∧ maxCovered triangle 3 = 3 :=
  ⟨triangle_maxCovered_two, triangle_maxCovered_three⟩

#print axioms MathlibExt.GameTheory.Matching.Contracts.Market.doctorChoice_isSome_iff_of_isStable
#print axioms MathlibExt.GameTheory.Matching.Contracts.Market.card_choose_eq_of_isStable

#print axioms MathlibExt.GameTheory.Matching.Contracts.Market.doctorChoice_doctorOptimal_union
#print axioms MathlibExt.GameTheory.Matching.Contracts.Admissions.doctorOptimal_eq_graph_residentDA
#print axioms MathlibExt.GameTheory.Matching.HousingMarket.eq_ttcAllocation_of_mem_strictCore

#print axioms MathlibExt.GameTheory.Matching.Contracts.Admissions.residentDA_truthful
#print axioms MatchingMarketsResidentTruthfulness.ex_reported_order_prefers_misreport
#print axioms MatchingMarketsSixHouses.round_values
#print axioms MatchingMarketsSixHouses.allocation
#print axioms MatchingMarketsSortedRoster.sorted_lift
#print axioms MatchingMarketsThreeApplicantTrace.trace_holders
