/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.QuarnetSupportOrdering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Four- and five-label regressions for weights, contraction, and cycle restriction. -/

namespace DomainsTest.Biology.Phylogenetics.QuarnetPuzzling

open Domains.Biology.Phylogenetics.QuarnetPuzzling
open Cslib.Bioinformatics.Phylogenetics.Splits (Compatible)
open Cslib.Algorithms.Lean.MetricTSP (tourCost)
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

private def L₄ : FourSet (Fin 4) := ⟨Finset.univ, by decide⟩

private theorem four_eq (L : FourSet (Fin 4)) : L = L₄ := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card L.val (L.property.trans (Fintype.card_fin 4).symm)

private theorem four_univ (I : Fintype (FourSet (Fin 4))) :
    @Finset.univ (FourSet (Fin 4)) I = {L₄} := by
  ext L
  rw [four_eq L]
  simp

private def A : Finset (Fin 4) := {1, 2}

private def quartet : Shape (Fin 4) := .quartet {{1, 2}, {0, 3}}

private def cycle : Shape (Fin 4) := .cycle (cyclicPairs [0, 1, 2, 3]) 0

private def quartetInput : DenseInput (Fin 4) where
  shape _ := quartet
  valid L := by
    rw [four_eq L]
    exact ⟨{1, 2}, {0, 3}, by decide, by decide, by decide, by decide, rfl⟩

private def cycleInput : DenseInput (Fin 4) where
  shape _ := cycle
  valid L := by
    rw [four_eq L]
    exact ⟨[0, 1, 2, 3], by decide, by decide, by decide, rfl, by decide⟩

private noncomputable def halfQuartet : WeightedInput (Fin 4) :=
  ⟨quartetInput, fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩⟩

example : cyclicPairs ([0, 1, 2, 3] : List (Fin 4)) = cyclicPairs [2, 1, 0, 3] := by decide

example : restrictedSides A L₄.val = {{1, 2}, {0, 3}} := by decide

example : splitSupport halfQuartet A = 1 := by
  have htwo : TwoTwo A L₄.val := by unfold TwoTwo; decide
  have hq : (quartetInput.shape L₄).quartetSides = some (restrictedSides A L₄.val) := by decide
  norm_num [splitSupport, four_univ, Finset.filter_singleton, htwo, hq, halfQuartet]

example : splitSupport cycleInput.unitWeights A = 0 := by
  have htwo : TwoTwo A L₄.val := by unfold TwoTwo; decide
  have hq : (cycleInput.shape L₄).quartetSides ≠ some (restrictedSides A L₄.val) := by decide
  norm_num [splitSupport, four_univ, Finset.filter_singleton, hq, htwo, DenseInput.unitWeights]

example : agreementScore halfQuartet quartetInput = 1 := by
  norm_num [agreementScore, halfQuartet, four_univ]

example : agreementScore halfQuartet cycleInput = 0 := by
  have h : halfQuartet.shape L₄ ≠ cycleInput.shape L₄ := by
    change quartet ≠ cycle
    intro he
    cases he
  norm_num [agreementScore, four_univ, h]

example : pairCost cycle (1 / 2) 0 1 = 5 / 4 := by
  have h : cycle.Close 0 1 := by unfold cycle Shape.Close; decide
  norm_num [pairCost, h]

example : pairCost cycle (1 / 2) 0 2 = 7 / 4 := by
  have h : ¬ cycle.Close 0 2 := by unfold cycle Shape.Close; decide
  norm_num [pairCost, h]

example : representativeDistance cycleInput.unitWeights 1 1 = 0 := by
  simp [representativeDistance]

example : representativeDistance cycleInput.unitWeights 1 3 = 2 := by
  have h : ¬ cycle.Close 1 3 := by unfold cycle Shape.Close; decide
  have hm : (1 : Fin 4) ∈ L₄.val ∧ (3 : Fin 4) ∈ L₄.val := by decide
  have hne : (1 : Fin 4) ≠ 3 := by decide
  norm_num [representativeDistance, four_univ, DenseInput.unitWeights, cycleInput, hm, hne,
    (pairCost_unit cycle 1 3).2 h]

private def resolved : BlobTree 3 where
  splits := {A}
  thick B hb := by rw [Finset.mem_singleton.mp hb]; unfold A IsThick; decide
  compatible B hb C hc := by
    rw [Finset.mem_singleton.mp hb, Finset.mem_singleton.mp hc]
    unfold A Compatible
    decide

example : (candidateTrees resolved [A]).map BlobTree.splits = [{A}, ∅] := by decide

example : IsConsensus quartetInput resolved := by
  intro B
  constructor
  · intro h
    obtain rfl := Finset.mem_singleton.mp h
    refine ⟨resolved.thick A h, ?_⟩
    intro L _
    rw [four_eq L]
    rfl
  · rintro ⟨_, h⟩
    have hcheck : ∀ B : Finset (Fin 4),
        (0 ∉ B ∧ 2 ≤ B.card ∧ B.card + 2 ≤ 4) →
        (restrictedSides B L₄.val = {{1, 2}, {0, 3}}) → B = A := by decide
    rename_i hB
    have htwo : TwoTwo B L₄.val := by
      have hc : ∀ B : Finset (Fin 4),
          (0 ∉ B ∧ 2 ≤ B.card ∧ B.card + 2 ≤ 4) →
          (B ∩ L₄.val).card = 2 ∧ (Bᶜ ∩ L₄.val).card = 2 := by decide
      exact hc B hB
    have hside := h L₄ htwo
    change Shape.quartet {{1, 2}, {0, 3}} = Shape.quartet (restrictedSides B L₄.val) at hside
    exact Finset.mem_singleton.mpr (hcheck B hB (Shape.quartet.inj hside).symm)

example : IsRepresentative halfQuartet (id : Fin 4 → Fin 4) quartetInput.unitWeights := by
  classical
  intro D
  rw [four_eq D]
  have hpre : preimages (id : Fin 4 → Fin 4) L₄ = {L₄} := by
    simp [preimages, four_univ, Finset.filter_singleton]
  have hrel : quartet.relabel (id : Fin 4 → Fin 4) = quartet := by
    simp [quartet, Shape.relabel]
  have hmark : quartet.mark = none := rfl
  simp [hpre, hrel, hmark, halfQuartet, quartetInput, DenseInput.unitWeights,
    Finset.filter_singleton]

private theorem cycle_distance_ge_one (a b : Fin 4) (hab : a ≠ b) :
    1 ≤ representativeDistance cycleInput.unitWeights a b := by
  have hd : representativeDistance cycleInput.unitWeights a b = pairCost cycle 1 a b := by
    simp [representativeDistance, four_univ, DenseInput.unitWeights, cycleInput, hab, L₄]
  rw [hd]
  by_cases h : cycle.Close a b
  · simp [(pairCost_unit cycle a b).1 h]
  · norm_num [(pairCost_unit cycle a b).2 h]

private theorem cycle_distance_eq_one (a b : Fin 4) (hab : a ≠ b) (h : cycle.Close a b) :
    representativeDistance cycleInput.unitWeights a b = 1 := by
  have hd : representativeDistance cycleInput.unitWeights a b = pairCost cycle 1 a b := by
    simp [representativeDistance, four_univ, DenseInput.unitWeights, cycleInput, hab, L₄]
  rw [hd, (pairCost_unit cycle a b).1 h]

example : IsExactTour cycleInput.unitWeights [0, 1, 2, 3] := by
  refine ⟨by decide, by decide, ?_⟩
  have h01 := cycle_distance_eq_one 0 1 (by decide) (by unfold cycle Shape.Close; decide)
  have h12 := cycle_distance_eq_one 1 2 (by decide) (by unfold cycle Shape.Close; decide)
  have h23 := cycle_distance_eq_one 2 3 (by decide) (by unfold cycle Shape.Close; decide)
  have h30 := cycle_distance_eq_one 3 0 (by decide) (by unfold cycle Shape.Close; decide)
  have hc : tourCost (representativeDistance cycleInput.unitWeights) [0, 1, 2, 3] = 4 := by
    norm_num [tourCost, Cslib.Algorithms.Lean.MetricTSP.pathFrom, h01, h12, h23, h30]
  intro other hnodup hall
  have hlen : other.length = 4 := by
    rw [← List.toFinset_card_of_nodup hnodup, hall, Finset.card_univ, Fintype.card_fin]
  match other with
  | [a, b, c, d] =>
    have hab : a ≠ b := by
      intro h
      subst b
      simp at hnodup
    have hbc : b ≠ c := by
      intro h
      subst c
      simp at hnodup
    have hcd : c ≠ d := by
      intro h
      subst d
      simp at hnodup
    have hda : d ≠ a := by
      intro h
      subst a
      simp at hnodup
    rw [hc]
    simp only [tourCost, Cslib.Algorithms.Lean.MetricTSP.pathFrom, List.cons_append,
      List.nil_append]
    linarith [cycle_distance_ge_one a b hab, cycle_distance_ge_one b c hbc,
      cycle_distance_ge_one c d hcd, cycle_distance_ge_one d a hda]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

example : IsReticulationOrder cycleInput [0, 3, 1, 2] := by
  refine ⟨by decide, by decide, fun h => ?_, fun _ D y hy => ?_⟩
  · norm_num at h
  · change some (0 : Fin 4) = some y at hy
    exact hy

example : ¬ IsReticulationOrder cycleInput [3, 0, 1, 2] := by
  intro h
  have hf := h.2.2.2 (by decide) L₄ 0 rfl
  change some (3 : Fin 4) = some 0 at hf
  exact (by decide : (3 : Fin 4) ≠ 0) (Option.some.inj hf)

private def unresolved : BlobTree 3 := Domains.Biology.Phylogenetics.QuarnetPuzzling.star 3

private def top₄ : Finset (Fin 4) := {1, 2, 3}

private def blocks₄ : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}}

private theorem unresolved_clusters : clusters unresolved = {top₄, {1}, {2}, {3}} := by decide

private theorem unresolved_blocks (C : Finset (Fin 4)) (hC : C ∈ clusters unresolved) :
    blocksAt unresolved C = if C = top₄ then blocks₄ else {Cᶜ} := by
  classical
  rw [unresolved_clusters] at hC
  have checked : ∀ C ∈ ({top₄, {1}, {2}, {3}} : Finset (Finset (Fin 4))),
      ∀ B : Finset (Fin 4),
        (B = Cᶜ ∨ B ∈ ({top₄, {1}, {2}, {3}} : Finset (Finset (Fin 4))) ∧ B ⊂ C ∧
          ¬ ∃ D ∈ ({top₄, {1}, {2}, {3}} : Finset (Finset (Fin 4))), B ⊂ D ∧ D ⊂ C) ↔
        B ∈ (if C = top₄ then blocks₄ else {Cᶜ}) := by decide
  ext B
  simpa only [blocksAt, unresolved_clusters, Finset.mem_insert, Finset.mem_filter] using
    checked C hC B

private theorem high_unresolved : highVertices unresolved = {top₄} := by
  classical
  ext C
  simp only [highVertices, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hC, hcard⟩
    rw [unresolved_blocks C hC] at hcard
    by_contra hne
    simp [hne] at hcard
  · rintro rfl
    have hC : top₄ ∈ clusters unresolved := by rw [unresolved_clusters]; simp
    refine ⟨hC, ?_⟩
    rw [unresolved_blocks top₄ hC, ite_eq_left rfl]
    decide

private def decoration₄ : Decoration 3 := ⟨cyclicPairs [{0}, {1}, {2}, {3}], {0}⟩

private def decorated₄ (C : Finset (Fin 4)) : Option (Decoration 3) :=
  if C = top₄ then some decoration₄ else none

private theorem decorated₄_eq {C : Finset (Fin 4)} {D : Decoration 3}
    (h : decorated₄ C = some D) : C = top₄ ∧ D = decoration₄ := by
  by_cases hC : C = top₄
  · exact ⟨hC, (by simpa [decorated₄, hC] using h : decoration₄ = D).symm⟩
  · simp [decorated₄, hC] at h

private def sunlet₄ : Network 3 where
  tree := unresolved
  decoration := decorated₄
  present C := by
    rw [high_unresolved]
    by_cases hC : C = top₄ <;> simp [decorated₄, hC]
  valid C D hd := by
    obtain ⟨rfl, rfl⟩ := decorated₄_eq hd
    have hC : top₄ ∈ clusters unresolved := by rw [unresolved_clusters]; simp
    rw [unresolved_blocks top₄ hC, ite_eq_left rfl]
    exact ⟨by decide, [{0}, {1}, {2}, {3}], by decide, by decide, rfl⟩
  rootable := by
    refine ⟨.cycle top₄, by simp [decorated₄], ?_⟩
    intro C D h
    obtain ⟨rfl, rfl⟩ := decorated₄_eq h
    exact Or.inl rfl

example : sunlet₄.HasProfile cycleInput := by
  intro L
  rw [four_eq L]
  apply Or.inr
  constructor
  · simp [BlobTree.Displays, sunlet₄, unresolved,
      Domains.Biology.Phylogenetics.QuarnetPuzzling.star]
  · refine ⟨top₄, decoration₄, by simp [sunlet₄, decorated₄], ?_⟩
    have hC : top₄ ∈ clusters unresolved := by rw [unresolved_clusters]; simp
    change decoration₄.InducesAtStar (blocksAt unresolved top₄) L₄ cycle
    rw [unresolved_blocks top₄ hC, ite_eq_left rfl]
    refine ⟨by decide, [{1}, {2}, {3}], by decide, by decide, rfl, by decide, by decide,
      Or.inl ⟨0, by decide, rfl⟩⟩

private def fiveCycle : Decoration 4 :=
  ⟨cyclicPairs [{0}, {1}, {2}, {3}, {4}], {0}⟩

private def fiveBlocks : Finset (Finset (Fin 5)) := {{0}, {1}, {2}, {3}, {4}}

private def fourOutsideMark : FourSet (Fin 5) := ⟨{1, 2, 3, 4}, by decide⟩

private def fourWithMark : FourSet (Fin 5) := ⟨{0, 1, 3, 4}, by decide⟩

example : fiveCycle.InducesAtStar fiveBlocks fourOutsideMark (.quartet {{1, 2}, {3, 4}}) := by
  refine ⟨?_, [{1}, {2}, {3}, {4}], ?_, ?_, rfl, ?_, ?_, Or.inr ⟨?_, 1, 2, 3, 4, ?_, rfl⟩⟩ <;>
    decide

example :
    fiveCycle.InducesAtStar fiveBlocks fourWithMark (.cycle (cyclicPairs [0, 1, 3, 4]) 0) := by
  refine ⟨?_, [{1}, {2}, {3}, {4}], ?_, ?_, rfl, ?_, ?_, Or.inl ⟨0, ?_, ?_⟩⟩ <;>
    first | decide | rfl

example : permitsRoot ({1, 2, 3, 4} : Finset (Fin 5)) {0} (.edge {1}) := by
  unfold permitsRoot
  decide

example : ¬ permitsRoot ({1, 2, 3, 4} : Finset (Fin 5)) {0} (.edge {1, 2, 3, 4}) := by
  unfold permitsRoot
  decide

private def top₆ : Finset (Fin 6) := {1, 2, 3, 4, 5}

private def right₆ : Finset (Fin 6) := {3, 4, 5}

private def twoBlobs : BlobTree 5 where
  splits := {right₆}
  thick B hB := by rw [Finset.mem_singleton.mp hB]; unfold IsThick; decide
  compatible B hB C hC := by
    rw [Finset.mem_singleton.mp hB, Finset.mem_singleton.mp hC]
    unfold Compatible
    decide

private def leftCycle₆ : Decoration 5 :=
  ⟨cyclicPairs [{0}, {1}, {2}, right₆], right₆⟩

private def rightCycle₆ (below : Finset (Fin 6)) : Decoration 5 :=
  ⟨cyclicPairs [{3}, {4}, {5}, right₆ᶜ], below⟩

private def bothCycles (below C : Finset (Fin 6)) : Option (Decoration 5) :=
  if C = top₆ then some leftCycle₆ else if C = right₆ then some (rightCycle₆ below) else none

-- Both marks point across the connecting edge. Neither cycle nor any edge
-- is in the region allowed by both reticulations.
example : ¬ IsRootable twoBlobs (bothCycles right₆ᶜ) := by
  rintro ⟨site, hSite, hRoot⟩
  have hne : right₆ ≠ top₆ := by decide
  have hL := hRoot top₆ leftCycle₆ (by simp [bothCycles])
  have hR := hRoot right₆ (rightCycle₆ right₆ᶜ) (by simp [bothCycles, hne])
  cases site with
  | edge E =>
    have h₁ : ¬ E ⊆ right₆ := by
      simpa [leftCycle₆, permitsRoot, show right₆ ≠ top₆ᶜ by decide] using hL
    have h₂ : E ⊂ right₆ := by simpa [rightCycle₆, permitsRoot] using hR
    exact h₁ h₂.le
  | cycle C =>
    change (bothCycles _ C).isSome at hSite
    by_cases hC : C = top₆
    · subst C
      exact (show ¬ permitsRoot right₆ (rightCycle₆ right₆ᶜ).below (.cycle top₆) by
        unfold rightCycle₆ permitsRoot
        decide) hR
    · have hr : C = right₆ := by
        by_contra hcr
        simp [bothCycles, hC, hcr] at hSite
      subst C
      exact (show ¬ permitsRoot top₆ leftCycle₆.below (.cycle right₆) by
        unfold leftCycle₆ permitsRoot
        decide) hL

-- Moving the second mark to its pendant branch at taxon 3 allows a single
-- root on the edge leading to taxon 1.
example : IsRootable twoBlobs (bothCycles {3}) := by
  refine ⟨.edge {1}, by unfold clusters twoBlobs; decide, ?_⟩
  intro C D hD
  by_cases hC : C = top₆
  · subst C
    have hd : leftCycle₆ = D := by simpa [bothCycles] using hD
    subst D
    unfold leftCycle₆ permitsRoot
    decide
  · by_cases hr : C = right₆
    · subst C
      have hd : rightCycle₆ {3} = D := by simpa [bothCycles, hC] using hD
      subst D
      unfold rightCycle₆ permitsRoot
      decide
    · simp [bothCycles, hC, hr] at hD

example : twiceSunletDistance 5 1 2 = 6 ∧ twiceSunletDistance 5 1 3 = 10 := by
  norm_num [twiceSunletDistance]

end DomainsTest.Biology.Phylogenetics.QuarnetPuzzling
