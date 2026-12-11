/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.JamesFiltration
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation

/-! # Order, deletion, loss of length, and the basepoint topology -/

noncomputable section

open AlgebraicTopology.James Set Topology

namespace JamesFiltrationTest

private abbrev a : Fin 3 → ℝ := ![2, 1, 3]
private abbrev b : Fin 3 → ℝ := ![1, 2, 3]
private abbrev nil : Fin 3 → ℝ := fun _ => 0
private abbrev shrink : C(ℝ, ℝ) := ⟨fun x => x * (x - 1), by fun_prop⟩
private lemma based : shrink 0 = 0 := by norm_num [shrink]
private abbrev smash (t : Fin 3 → ℝ) : SmashPowerSucc (0 : ℝ) 2 := Quotient.mk _ t
private abbrev layer (t : Fin 3 → ℝ) := smashHomeomorphLayer (0 : ℝ) 2 (smash t)

private lemma outside_a : a ∉ fatWedge (0 : ℝ) 3 := by
  rintro ⟨i, h⟩; fin_cases i <;> norm_num [a] at h

-- A full-length word survives and retains its order, but a continuous based map may send
-- a nonbasepoint letter to zero. It then really lands in the preceding stage and its image
-- in the filtration quotient is the collapsed class.
example : layer a ≠ layer b ∧ layer a ≠ layer nil ∧
    mapStage 0 shrink based 3 (project 0 a) = inclusion 0 2 (project 0 ![(2 : ℝ), 6]) ∧
    mapLayer 0 shrink based 2 (layer a) = layer nil := by
  constructor
  · intro h
    have he := (smashHomeomorphLayer (0 : ℝ) 2).injective h
    rcases (collapseRelation_iff _ a b).mp (Quotient.exact he) with eq | hm
    · have := congrFun eq 0; norm_num [a, b] at this
    · exact outside_a hm.1
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := (smashHomeomorphLayer (0 : ℝ) 2).injective h
    rcases (collapseRelation_iff _ a nil).mp (Quotient.exact he) with eq | hm
    · have := congrFun eq 0; norm_num [a, nil] at this
    · exact outside_a hm.1
  · rw [mapStage_project, inclusion_project, project_eq_iff]
    norm_num [word, List.ofFn_succ, Function.comp_def, shrink, a, Fin.cons]
  · change mapLayer 0 shrink based 2 (smashHomeomorphLayer 0 2 (Quotient.mk _ a)) = _
    rw [smashHomeomorphLayer_natural, mapSmash_project]
    apply congrArg (smashHomeomorphLayer (0 : ℝ) 2)
    apply Quotient.sound; apply (collapseRelation_iff _ _ _).mpr; right
    exact ⟨⟨1, by norm_num [a, shrink]⟩, ⟨0, rfl⟩⟩

-- Deleting the basepoint retains the other two letters even though this word will be
-- collapsed in the third filtration quotient.
example : project (0 : ℝ) ![2, 0, 6] = project 0 ![2, 6, 0] ∧
    project (0 : ℝ) ![2, 0, 6] ≠ project 0 nil := by
  constructor
  · apply (project_eq_iff _).mpr; norm_num [word, List.ofFn_succ, Fin.cons]
  · intro h; have hw := (project_eq_iff _).mp h
    norm_num [word, nil, List.ofFn_succ, Fin.cons] at hw

-- The closed-basepoint criterion is sharp even for n=0. The same underlying Sierpiński
-- space gives opposite answers for its two possible choices of basepoint in every degree.
example (n : ℕ) :
    IsClosedEmbedding (inclusion False n) ∧ ¬ IsClosedEmbedding (inclusion True n) := by
  rw [isClosedEmbedding_inclusion_iff, isClosedEmbedding_inclusion_iff]
  constructor
  · have h : ({False} : Set Prop) = {True}ᶜ := by ext p; classical simp
    rw [h]; exact isOpen_singleton_true.isClosed_compl
  · intro h
    have hs : (True : Prop) ⤳ False := by rw [specializes_iff_nhds, nhds_false]; exact le_top
    have := hs.mem_closed h (by simp : True ∈ ({True} : Set Prop)); simp at this

end JamesFiltrationTest
