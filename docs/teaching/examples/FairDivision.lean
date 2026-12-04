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

example : (∃ A, IsCompletedSourceMaxNashWelfare heavy A) ∧
    ∀ A, IsCompletedSourceMaxNashWelfare heavy A → IsEF1 heavy A ∧ IsParetoOptimal heavy A :=
  exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal
    (fun i g => by unfold heavy; split_ifs <;> norm_num)

-- Removing a chore can increase the value of the target bundle, including one's own.
example (A : Unit → Unit) : ¬ IsEF1 (fun (_ _ : Unit) => (-1 : ℝ)) A := by
  have hb : bundle A () = {()} := by ext x; simp [bundle]
  intro h
  obtain ⟨g, _, hg⟩ := h () () (by rw [hb]; simp)
  cases g
  norm_num [value, hb, bundleValue] at hg

example : ¬ Nonempty (Unit → Fin 0) := fun ⟨A⟩ => (A ()).elim0

open RobertsonWebb in
example : let A := cutAndChoose ![cutter, tieChooser]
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

end FurtherChecks

end AtlasTeaching.FairDivision
