/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.FreeLoopSectors
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Tactic

noncomputable section

open LoopSector Set Function
open scoped unitInterval LoopSector

namespace FreeLoopSectorsTest

private abbrev T := AddCircle (1 : ℝ)
private abbrev Z := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))
private abbrev π : ℝ → T := (↑)
private def deck (k : ℤ) : Z :=
  Multiplicative.ofAdd ⟨(k : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩⟩
private abbrev uc : IsQuotientCoveringMap π Z :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative ..
local instance : ContinuousConstSMul Z ℝ := uc.toContinuousConstSMul
private def travel (k : ℤ) : C(I, ℝ) := ⟨fun t ↦ k * (t : ℝ), by fun_prop⟩
private def turn (k : ℤ) : Loop T :=
  ⟨⟨fun t ↦ π (travel k t), uc.continuous.comp (travel k).continuous⟩, by
    change π ((k : ℝ) * 0) = π ((k : ℝ) * 1)
    simp only [mul_zero, mul_one]; exact (AddCircle.coe_eq_zero_iff _ |>.mpr ⟨k, by simp⟩).symm⟩
private lemma integral (k : ℤ) : label uc (turn k) = ConjClasses.mk (deck k) := by
  apply label_from_lift uc (turn k) (travel k) (fun _ ↦ rfl)
  change (k : ℝ) * 1 = k + k * 0; ring

-- The initial-to-terminal convention labels a clockwise triple turn by -3, not +3.
example : label uc (turn (-3)) ≠ ConjClasses.mk (deck 3) := by
  rw [integral, Ne, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
  intro h; have e := congrArg (fun g : Z ↦ g.toAdd.val) h
  change ((-3 : ℤ) : ℝ) = ((3 : ℤ) : ℝ) at e; norm_num at e

private abbrev two : T → T := (2 • · : T → T)
private abbrev K := Multiplicative (nsmulAddMonoidHom (α := T) 2).ker
private abbrev dc : IsQuotientCoveringMap two K :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).toMultiplicative ..
private def halfPath (k : ℤ) : C(I, T) :=
  ⟨fun t ↦ π (travel k t / 2), uc.continuous.comp (by fun_prop)⟩
private lemma doubles (k : ℤ) (t : I) : two (halfPath k t) = (turn k).val t := by
  change 2 • π (travel k t / 2) = π (travel k t)
  rw [← AddCircle.coe_nsmul]; congr 1; rw [two_nsmul]; ring
private def halfStep (k : ℤ) : K := Multiplicative.ofAdd ⟨π (k / 2), by
  change 2 • π ((k : ℝ) / 2) = 0; rw [← AddCircle.coe_nsmul, two_nsmul]
  apply (AddCircle.coe_eq_zero_iff _).mpr; exact ⟨k, by simp⟩⟩
private lemma modTwo (k : ℤ) : label dc (turn k) = ConjClasses.mk (halfStep k) := by
  apply label_from_lift dc (turn k) (halfPath k) (doubles k)
  change π (((k : ℝ) * 1) / 2) = π ((k : ℝ) / 2) + π (((k : ℝ) * 0) / 2); simp

-- In the double covering the identity loop and the double turn have the same label, but
-- lie in distinct path components even of the full compact-open free-loop space.
example : label dc (turn 0) = label dc (turn 2) ∧ ¬ Joined (turn 0) (turn 2) := by
  constructor
  · rw [modTwo, modTwo]; congr 1; apply Multiplicative.toAdd.injective; apply Subtype.ext
    change π (((0 : ℤ) : ℝ) / 2) = π (((2 : ℤ) : ℝ) / 2)
    norm_num; exact (AddCircle.coe_eq_zero_iff _ |>.mpr ⟨1, by simp⟩).symm
  · intro path; have e := same_label_of_joined uc path
    rw [integral, integral, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at e
    have eq := congrArg (fun g : Z ↦ g.toAdd.val) e
    change ((0 : ℤ) : ℝ) = ((2 : ℤ) : ℝ) at eq; norm_num at eq

private lemma affine (h : Z) : ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ v, A v = h • v :=
  ⟨(AffineEquiv.constVAdd ℝ ℝ h.toAdd.val).toAffineMap, fun _ ↦ rfl⟩

-- Go from 0 to 1 by a detour. Halfway in time its lift is 3/2; straightening it halfway
-- gives 1, while the fully straight lift is 1/2. Check the actual circle value, not just a
-- class of paths with the same endpoints.
private def detour : Twisted ℝ (deck 1) :=
  ⟨⟨fun t ↦ (t : ℝ) + 4 * (t : ℝ) * (1 - (t : ℝ)), by fun_prop⟩, by
    change (1 : ℝ) + 4 * 1 * (1 - 1) = ((1 : ℤ) : ℝ) + (0 + 4 * 0 * (1 - 0)); norm_num⟩
private abbrev mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
example : (deformation uc affine (deck 1) (mid, forgetStart uc detour)).val.val mid = π 1 := by
  rw [deformation_lift]; apply congrArg π
  have h0 : detour.val 0 = 0 := by norm_num [detour]
  have hm : detour.val mid = 3 / 2 := by norm_num [detour, mid]
  have he : deck 1 • (0 : ℝ) = 1 := by change ((1 : ℤ) : ℝ) + 0 = 1; norm_num
  rw [h0, hm, he]; norm_num [mid, AffineMap.lineMap_apply_module]

-- If the source is discrete, every twisted path is constant. The sector indexed by any
-- nonidentity deck transformation is actually empty, not an extra component of free loops.
example {G E B : Type*} [Group G] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace B] [MulAction G E] {p : E → B} (hp : IsQuotientCoveringMap p G)
    (g : G) (hg : g ≠ 1) : IsEmpty (Sector hp g) := by
  let _ := hp.toContinuousConstSMul
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨a, _⟩ := Quotient.mk_surjective ((sectorHomeomorph hp g).symm z)
  have hc := ((IsLocallyConstant.iff_continuous a.val).mpr a.val.continuous)
    |>.apply_eq_of_preconnectedSpace 1 0
  apply hg; apply hp.isCancelSMul.right_cancel' _ _ (a.val 0)
  rw [← a.property, one_smul]; exact hc

-- The library homotopy packages fixed straight loops and preservation of evaluation together.
example (k : ℤ) (t : I) (a : Sector uc (deck k)) :
    LoopSector.eval ((straightening uc affine (deck k)) (t, a)).val = LoopSector.eval a.val :=
  ((straightening uc affine (deck k)).prop t).1 a

end FreeLoopSectorsTest
