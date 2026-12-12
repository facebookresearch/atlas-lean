/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.UniversalAbelian
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

noncomputable section

open AbelianCover Set Function FundamentalGroup
open scoped unitInterval commutatorElement

namespace UniversalAbelianTest

private abbrev T := UnitAddCircle
private abbrev realProj : ℝ → T := (↑)
private lemma realCover : IsCoveringMap realProj := AddCircle.isCoveringMap_coe (1 : ℝ)
private instance : LocallyPathConnectedSpace T :=
  (realCover.isQuotientMap QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
private instance : SemilocallySimplyConnectedSpace T := by
  let : ChartedSpace ℝ T := realCover.isLocalHomeomorph.chartedSpace QuotientAddGroup.mk_surjective
  exact ChartedSpace.semilocallySimplyConnectedSpace ℝ T
private instance : IsCyclic (FundamentalGroup T 0) :=
  (AddCircle.windingNumberIso (0 : T)).isCyclic.mpr inferInstance

-- The circle's universal abelian cover is the real line with its usual projection and mark.
private lemma real_model :
    ∃ j : ℝ ≃ₜ Space (0 : T), j 0 = mark 0 ∧ projection 0 ∘ j = realProj := by
  apply (model_iff realCover (⟨0, by simp [realProj]⟩ : realProj ⁻¹' {(0 : T)})).mpr
  rw [commutator_eq_bot, MonoidHom.range_eq_bot_iff]; exact Subsingleton.elim ..

private def triple (y : T) := 3 • y
private lemma tripleCover : IsCoveringMap triple :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 3).isCoveringMap
private abbrev third : T := (((1 / 3 : ℝ)) : T)
private lemma triple_third : triple third = 0 := by
  change 3 • (↑(1 / 3 : ℝ) : T) = 0
  rw [← AddCircle.coe_nsmul, show 3 • (1 / 3 : ℝ) = 1 by norm_num, AddCircle.coe_period]
private lemma third_ne : third ≠ 0 := by
  have eq : ZMod.toAddCircle (1 : ZMod 3) = third := by
    simpa [third] using ZMod.toAddCircle_natCast (N := 3) 1
  rw [← eq, ne_eq, ZMod.toAddCircle_eq_zero]; decide
private def shifted : C(ℝ, T) := ⟨fun u ↦ ((↑((u + 1) / 3) : T)), by fun_prop⟩
private lemma shifted_proj : triple ∘ shifted = realProj := by
  funext u
  change 3 • (↑((u + 1) / 3) : T) = (u : T)
  rw [← AddCircle.coe_nsmul, show 3 • ((u + 1) / 3) = u + 1 by simp [nsmul_eq_mul]; ring,
    AddCircle.coe_add, AddCircle.coe_period, add_zero]

-- Prescribe the nonzero third-turn, not zero, as target for the universal factor. In the real
-- line coordinates its value at every u is (u+1)/3 modulo one, and it repeats after three.
example : ∃ (j : ℝ ≃ₜ Space (0 : T)) (f : C(Space (0 : T), T)),
    f (mark 0) ≠ 0 ∧ IsCoveringMap f ∧ Surjective f ∧
      (∀ u : ℝ, f (j u) = (↑((u + 1) / 3) : T)) ∧ f (j 2) = 0 := by
  let b : triple ⁻¹' {(0 : T)} := ⟨third, triple_third⟩
  have H := (abelian_iff tripleCover tripleCover.surjective b).mpr
    (by rw [commutator_eq_bot]; exact bot_le)
  have := H.2
  obtain ⟨f, ⟨hb, hf, hc, hs⟩, _⟩ := universal b H.1
  obtain ⟨j, hj, hq⟩ := real_model
  have heq : f ∘ j = shifted := tripleCover.eq_of_comp_eq (f.continuous.comp j.continuous)
    shifted.continuous (by rw [← Function.comp_assoc, hf, hq, shifted_proj]) 0
    (by change f (j 0) = _; rw [hj, hb]; simp [shifted, b, third])
  refine ⟨j, f, hb ▸ third_ne, hc, hs, congrFun heq, ?_⟩
  have h := congrFun heq 2
  change f (j 2) = (↑(((2 : ℝ) + 1) / 3) : T) at h
  rwa [show ((2 : ℝ) + 1) / 3 = 1 by norm_num, AddCircle.coe_period] at h

-- The triple circle cover is abelian but is not universal. Even if the image of its mark
-- is left unspecified, it cannot map back over the circle to the universal abelian cover.
example : ¬ ∃ f : C(T, Space (0 : T)), projection 0 ∘ f = triple := by
  let b : triple ⁻¹' {(0 : T)} := ⟨third, triple_third⟩
  have H := (abelian_iff tripleCover tripleCover.surjective b).mpr
    (by rw [commutator_eq_bot]; exact bot_le)
  have := H.2
  intro h
  obtain ⟨j, _, _⟩ := (unique_unmarked b H.1).mp h
  obtain ⟨l, _, _⟩ := real_model
  have := (j.trans l.symm).compactSpace
  exact not_bddAbove_univ (isCompact_univ (X := ℝ)).bddAbove

-- Nonabelian boundary. The generators really do not commute in the free group on two
-- letters (witness the two intersecting transpositions), but their commutator closes at every
-- sheet of the universal abelian cover whenever this is the supplied presentation of π₁.
private def s3 : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
private lemma word_ne : ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ ≠ 1 := by
  intro h
  have hb := congrArg s3 h
  simp [s3, commutatorElement_def] at hb
  exact (by decide : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 *
    (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹) ≠ 1) hb

example {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x : X) (w : FundamentalGroup X x ≃* FreeGroup (Fin 2))
    (a : projection x ⁻¹' {x}) : let g := w.symm (FreeGroup.of 0); let h := w.symm (FreeGroup.of 1)
    ⁅g,h⁆ ≠ 1 ∧ (covering x).monodromy (⁅g,h⁆ : FundamentalGroup X x).asHom a = a := by
  dsimp only
  constructor
  · intro hx;apply word_ne;simpa only [map_commutatorElement, MulEquiv.apply_symm_apply, map_one]
      using congrArg w hx
  · apply (sheetEquiv x).injective;rw [sheetEquiv_monodromy, map_commutatorElement]
    simp [commutatorElement_def]

-- A nonzero starting sheet in the inverse grid coordinates: the third generator changes its
-- own coordinate and leaves the first two fixed. This client assumes the stated free basis.
example {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x : X) (w : FundamentalGroup X x ≃* FreeGroup (Fin 3)) :
    let a := (grid x w).symm (Finsupp.single 1 (-4))
    grid x w ((covering x).monodromy (w.symm (FreeGroup.of 2)).asHom a) =
      Finsupp.single 1 (-4) + Finsupp.single 2 1 := by
  dsimp only; rw [grid_step, Equiv.apply_symm_apply]

end UniversalAbelianTest
