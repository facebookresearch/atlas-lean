/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.CentralLineComplement

noncomputable section
open scoped Classical
open CentralLineComplement Set Metric Module
open scoped LinearAlgebra.Projectivization
namespace CentralLineTest

-- The x- and y-axes are coplanar. Sign reversal does not contribute a third line;
-- the complement of the two lines has four missing directions and free rank three.
private def axis (i : Fin 3) : ℙ ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Projectivization.mk ℝ (EuclideanSpace.single i 1) (by simp)

private lemma distinct : axis 0 ≠ axis 1 := by
  intro h
  obtain ⟨c, e⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
  have bad := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) e
  norm_num [PiLp.single_apply] at bad

example : (directions {axis 0, axis 1}).card = 4 := by
  rw [card_directions, Finset.card_pair distinct]

private def base : outside {axis 0, axis 1} := by
  refine ⟨EuclideanSpace.single 2 1, fun l hl h ↦ ?_⟩
  rcases Finset.mem_insert.mp hl with rfl | h1
  · change _ ∈ (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have bad := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hc
    norm_num [PiLp.single_apply] at bad
  · obtain rfl := Finset.mem_singleton.mp h1
    change _ ∈ (ℝ ∙ EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have bad := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hc
    norm_num [PiLp.single_apply] at bad

example : (radial {axis 0, axis 1} (Finset.insert_nonempty ..) base).2.val = 1 := by
  rw [(radial_coordinates _ _ _).2]; simp [base]

example (x : outside ({axis 0, axis 1} : Finset _)) :
    Nonempty (FundamentalGroup _ x ≃* FreeGroup (Fin 3)) := by
  have g := fundamental_group (E := EuclideanSpace ℝ (Fin 3)) (by simp) {axis 0, axis 1} x
  obtain ⟨iso⟩ := g
  have h : 2 * ({axis 0, axis 1} : Finset _).card - 1 = 3 := by rw [Finset.card_pair distinct]
  exact ⟨iso.trans (FreeGroup.freeGroupCongr (finCongr h))⟩

example (l : ℙ ℝ (EuclideanSpace ℝ (Fin 3))) :
    Projectivization.mk ℝ (-l.rep) (neg_ne_zero.mpr l.rep_ne_zero) = l := by
  conv_rhs => rw [← l.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' ℝ ..).mpr
  exact ⟨-1, neg_one_smul ℝ _⟩

-- With no deleted line the origin survives; splitting off a positive radius here would be wrong.
example : (0 : EuclideanSpace ℝ (Fin 3)) ∈ outside ∅ := by simp [outside]

end CentralLineTest
end
