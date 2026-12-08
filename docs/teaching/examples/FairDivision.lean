/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.FairDivision.PositiveGoods
import MathlibExtTest.GameTheory.FairDivision.RentalHarmony
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExtTest.GameTheory.FairDivision.DraftExercises
import MathlibExtTest.GameTheory.FairDivision.CakeDivisionExercises
import MathlibExt.GameTheory.FairDivision.RoundRobin
import MathlibExt.GameTheory.FairDivision.TwoAgentEFX
import MathlibExt.GameTheory.FairDivision.MaxNashWelfareSource
import MathlibExtTest.GameTheory.FairDivision.SelfridgeConway
import MathlibExt.GameTheory.FairDivision.RentalHarmony
import MathlibExt.GameTheory.MechanismDesign.WalrasianWelfare

/-!
# Fair division capstone

An importing client for the teaching guide. Each example below asks Lean for an answer of the
stated type; in particular the cut-and-choose matrix is computed from actual interval measures,
not supplied as input to a correctness lemma.
-/

namespace AtlasTeaching.FairDivision

open MathlibExt.GameTheory.FairDivision
open Indivisible
open MathlibExtTest.GameTheory.FairDivision.PositiveGoods
open MathlibExtTest.GameTheory.FairDivision.CakeDivisionExercises

-- One allocation, three utility profiles. The first proof certifies the removal that works
-- and the removal that leaves envy: losing a light good leaves the heavy good in the rival bundle.
example : value heavy split 0 = 1 ∧ bundleValue heavy 0 ((bundle split 1).erase 0) = 1 ∧
    bundleValue heavy 0 ((bundle split 1).erase 2) = 3 := heavy_removals
example : IsEF1 heavy split ∧ ¬ IsEFX heavy split := heavy_isEF1_not_isEFX
example : IsEFX unitWeight split ∧ ¬ IsEF unitWeight split ∧ ¬ IsProportional unitWeight split :=
  units_isEFX_not_isEF_not_isProportional
example : IsEFXPositive withZero split ∧ ¬ IsEFX withZero split := zero_isEFXPositive_not_isEFX

-- On the same heavy profile, another complete allocation *is* all-goods EFX. The earlier
-- example refutes a converse for a fixed allocation, not EFX existence for the profile.
example : ∃ A : Fin 3 → Fin 2, IsEFX heavy A :=
  exists_isEFX_fin_two heavy (fun i g => by unfold heavy; split_ifs <;> norm_num)

-- The one-good economy can select the agent who values the good at one, even though the
-- other agent values it at two. Fairness is proved for this tie choice as well.
example : IsSourceMaxNashWelfare twoStageGapVal twoStageGapAlloc :=
  ⟨{0}, twoStageGap_isSourceMaxNashWelfareFor⟩
example : ¬ IsMaxNashWelfare twoStageGapVal twoStageGapAlloc := twoStageGap_not_isMaxNashWelfare

section Cake
open RobertsonWebb

-- The cutter accepts a plateau of half-cuts, but the protocol uses the least endpoint.
example : cutter.halfCut = 1 / 4 := cutter_halfCut
example : cutAndChoose ![cutter, strictChooser] = ![Set.Icc 0 (1 / 4), Set.Ioc (1 / 4) 1] :=
  cutAndChoose_strict
example : let A := cutAndChoose ![cutter, strictChooser]
    cutter.measure.real (A 0) = 1 / 2 ∧ cutter.measure.real (A 1) = 1 / 2 ∧
    strictChooser.measure.real (A 0) = 3 / 8 ∧ strictChooser.measure.real (A 1) = 5 / 8 :=
  strict_crossValues
example : let V := ![cutter, strictChooser]; let A := cutAndChoose V
    (V 0).measure.real (A 0) ≤ (V 0).measure.real (A 0) ∧
    (V 0).measure.real (A 1) ≤ (V 0).measure.real (A 0) ∧
    (V 1).measure.real (A 0) < (V 1).measure.real (A 1) ∧
    (V 1).measure.real (A 1) ≤ (V 1).measure.real (A 1) := strict_envy_inequalities

end Cake

section ThreeAgents
open SelfridgeConway RobertsonWebb
open MathlibExtTest.GameTheory.FairDivision.SelfridgeConway

-- This run really trims, and the trimmer is forced to take the trimmed piece.
example : runB.IsLegal profileB := runB_isLegal
example : IsCakePartition (runB.allocation profileB) ∧
    IsEnvyFree profileB (runB.allocation profileB) ∧
    RobertsonWebb.IsProportional profileB (runB.allocation profileB) := runB_fair
example (V : Fin 3 → RWValuation) : ∃ ρ : Run, ρ.IsLegal V := exists_isLegal V
example (V : Fin 3 → RWValuation) {ρ : Run} (h : ρ.IsLegal V) :
    IsEnvyFree V (ρ.allocation V) := h.isEnvyFree_allocation
end ThreeAgents

section Rent
open RentalHarmony
open MathlibExtTest.GameTheory.FairDivision.RentalHarmony

-- Room 0 costs seven tenths and room 1 costs three tenths. The two threshold tenants
-- have different favorite rooms; the identity permutation assigns both a favorite.
example : let p : Fin 2 → ℝ := ![7 / 10, 3 / 10]
    p ∈ priceSimplex (Fin 2) ∧
      ∀ i, Equiv.refl (Fin 2) i ∈ thresholdDemand ![4 / 5, 3 / 5] i p := by
  dsimp only
  constructor
  · refine mem_priceSimplex.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [thresholdDemand]

end Rent

section FurtherChecks
open MathlibExtTest.GameTheory.FairDivision.DraftExercises

-- The legal draft need not pass the all-goods test: removing good 1 leaves 9 rather than 4.
example : let A := roundRobinAllocation (Equiv.refl (Fin 2)) picks
    IsEF1 weights A ∧ ¬ IsEFX weights A := by
  dsimp only
  let A := roundRobinAllocation (Equiv.refl (Fin 2)) picks
  have h0 : bundle A 0 = {0, 1} := by decide
  have h1 : bundle A 1 = {2} := by decide
  refine ⟨legal.isEF1 (fun i g => ?_), ?_⟩
  · fin_cases i <;> fin_cases g <;> norm_num [weights]
  · intro h
    have hmem : (1 : Fin 3) ∈ bundle A 0 := by rw [h0]; decide
    have hn : bundleValue weights 1 ((bundle A 0).erase 1) ≤ value weights A 1 := h 1 0 1 hmem
    norm_num [value, h0, h1, bundleValue, weights] at hn

example : ¬ IsEF heavy split := fun h => heavy_isEF1_not_isEFX.2
  (isEF_to_isEFX heavy split (fun i g => by unfold heavy; split_ifs <;> norm_num) h)

theorem completedMNW {ι γ : Type*} [Finite ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    [Nonempty ι] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    (∃ A, IsCompletedSourceMaxNashWelfare v A) ∧
    ∀ A, IsCompletedSourceMaxNashWelfare v A → IsEF1 v A ∧ IsParetoOptimal v A :=
  exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal hv

theorem heavyCompletedMNW : (∃ A, IsCompletedSourceMaxNashWelfare heavy A) ∧
    ∀ A, IsCompletedSourceMaxNashWelfare heavy A → IsEF1 heavy A ∧ IsParetoOptimal heavy A :=
  completedMNW heavy (fun i g => by unfold heavy; split_ifs <;> norm_num)

-- Removing a chore can increase the value of the target bundle, including one's own.
example (A : Unit → Unit) : ¬ IsEF1 (fun (_ _ : Unit) => (-1 : ℝ)) A := by
  have hb : bundle A () = {()} := by ext x; simp [bundle]
  intro h
  obtain ⟨g, _, hg⟩ := h () () (by rw [hb]; simp)
  cases g
  norm_num [value, hb, bundleValue] at hg

example : ¬ Nonempty (Unit → Fin 0) := fun ⟨A⟩ => (A ()).elim0

open RobertsonWebb in
theorem tieAllocation : cutAndChoose ![cutter, tieChooser] =
    ![Set.Ioc (1 / 4) 1, Set.Icc 0 (1 / 4)] := cutAndChoose_tie

open RobertsonWebb in
theorem tieValues : let A := cutAndChoose ![cutter, tieChooser]
    cutter.measure.real (A 0) = 1 / 2 ∧ cutter.measure.real (A 1) = 1 / 2 ∧
    tieChooser.measure.real (A 0) = 1 / 2 ∧ tieChooser.measure.real (A 1) = 1 / 2 := tie_crossValues

open SelfridgeConway RobertsonWebb in
example (V : Fin 3 → RWValuation) : IsEnvyFree V (selfridgeConway V) ∧
    ∀ ρ : Run, (ρ.cutPoints V).card ≤ 5 :=
  ⟨isEnvyFree_selfridgeConway V, fun ρ => ρ.card_cutPoints_le⟩

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction in
example {ι M : Type*} [Fintype ι] [Fintype M] {v : ι → Finset M → ℝ} {A B : ι → Finset M}
    {p : M → ℝ} (h : IsWalrasian v A p) (hb : Set.univ.PairwiseDisjoint B) :
    ∑ i, v i (B i) ≤ ∑ i, v i (A i) := h.sum_le hb

section CakeControls
open RobertsonWebb

-- B.5: the general protocol proof and the four computed comparisons have different inputs.
theorem strictFairByProtocol : IsEnvyFree ![cutter, strictChooser]
    (cutAndChoose ![cutter, strictChooser]) := cutAndChoose_isEnvyFree _

theorem strictFairByValues : IsEnvyFree ![cutter, strictChooser]
    (cutAndChoose ![cutter, strictChooser]) := strict_isEnvyFree

-- D.11: empty shares pass every envy comparison, but fail the half-share bound.
theorem emptyCakeControl (V : Fin 2 → RWValuation) :
    IsEnvyFree V (fun _ => ∅) ∧ ¬ RobertsonWebb.IsProportional V (fun _ => ∅) := by
  refine ⟨fun _ _ => le_rfl, fun h => ?_⟩
  have h0 := h 0
  norm_num [MeasureTheory.measureReal_empty] at h0

end CakeControls

section RentControls
open RentalHarmony MathlibExtTest.GameTheory.FairDivision.RentalHarmony

-- C.8: discharge the hypotheses of the existence theorem, not just the equal-price example.
theorem thresholdRent : ∃ p ∈ priceSimplex (Fin 2), ∃ σ : Equiv.Perm (Fin 2),
    ∀ i, σ i ∈ thresholdDemand ![1 / 3, 2 / 3] i p :=
  exists_prices_perm_mem_demand (thresholdDemand _)
    (fun i p _ => thresholdDemand_nonempty _ i p) (thresholdDemand_closed _)
    (thresholdDemand_miserly _ (fun i => by fin_cases i <;> norm_num))

-- D.13: each preference profile rules out every permutation, not just a proposed price.
theorem rentWithoutMiserliness :
    (∀ p (σ : Equiv.Perm (Fin 2)), ¬ ∀ i, σ i ∈ constFavorite i p) ∧
    ¬ ∀ i, ∀ p ∈ priceSimplex (Fin 2), ∀ j, p j = 0 → ∀ k ∈ constFavorite i p, p k = 0 :=
  ⟨constFavorite_no_harmony, constFavorite_not_miserly⟩

theorem rentWithoutClosedness :
    (∀ p (σ : Equiv.Perm (Fin 2)), ¬ ∀ i, σ i ∈ openSwitch i p) ∧
    ¬ ∀ i j, IsClosed {p | p ∈ priceSimplex (Fin 2) ∧ j ∈ openSwitch i p} :=
  ⟨openSwitch_no_harmony, openSwitch_not_closed⟩

end RentControls

section MarketControl
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

-- D.12: the only bidder values the only item at one. At price two it demands the empty bundle.
private def marketValue (_ : Unit) (S : Finset Unit) : ℝ := if () ∈ S then 1 else 0

theorem unsoldMarketControl :
    Set.univ.PairwiseDisjoint (fun _ : Unit => (∅ : Finset Unit)) ∧
    (∀ _ : Unit, (0 : ℝ) ≤ 2) ∧
    (∀ (i : Unit) (S : Finset Unit), marketValue i S - ∑ _ ∈ S, (2 : ℝ) ≤ marketValue i ∅) ∧
    ¬ IsWalrasian marketValue (fun _ => ∅) (fun _ => 2) := by
  refine ⟨fun _ _ _ _ _ => Finset.disjoint_empty_left _, fun _ => by norm_num, ?_, ?_⟩
  · intro i S
    by_cases h : () ∈ S
    · have hs : S = {()} := by ext x; cases x; simp [h]
      rw [hs]; norm_num [marketValue]
    · have hs : S = ∅ := by ext x; cases x; simp [h]
      rw [hs]; norm_num [marketValue]
  · intro heq
    have h := heq.unallocated_price_eq_zero () (fun _ => Finset.notMem_empty _)
    norm_num at h

theorem unsoldLosesWelfare : marketValue () ∅ < marketValue () {()} := by norm_num [marketValue]

end MarketControl

end FurtherChecks

end AtlasTeaching.FairDivision
