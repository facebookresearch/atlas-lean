/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.SpectralObject.StableImageConvergence
import MathlibExt.Algebra.Homology.SpectralSequence.FiniteInverseSequence
import Mathlib.Data.ZMod.Basic

/-!
# Stable kernel images with finite torsion coefficients

The constant inverse tower on ℤ/6 has restriction multiplication by 2. Its limiting cone is
constructed explicitly, and its kernel tower is Mittag–Leffler because the stage groups
are finite. The class 3 is a nonzero kernel class, gives an actual inverse-limit class via
the general kernel-limit comparison, and maps to 3 under the stable edge. A separate
finite constant tower exercises the earned eventual transition-isomorphism theorem.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteTorsionStableImageTests

private abbrev M := AddCommGrpCat.of (ZMod 6)
private abbrev G : ℕᵒᵖ ⥤ AddCommGrpCat := (Functor.const ℕᵒᵖ).obj M

private def twice : M ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun x => x + x
    map_zero' := by simp
    map_add' := by intros; abel }

private def γ : G ⟶ (Functor.const ℕᵒᵖ).obj M where
  app _ := twice
  naturality _ _ _ := by simp

private def constantCone : Cone G where
  pt := M
  π := 𝟙 G

private def constantConeIsLimit : IsLimit constantCone where
  lift d := d.π.app (op 0)
  fac d j := by
    have hj := d.w ((homOfLE (Nat.zero_le j.unop)).op)
    simpa only [G, Functor.const_obj_map, Category.comp_id] using hj.symm
  uniq d m hm := by
    have h := hm (op 0)
    simpa only [constantCone, NatTrans.id_app, Category.comp_id] using h

private theorem finiteStages (j : ℕᵒᵖ) : Finite (G.obj j) := inferInstance

private theorem kernelMittagLeffler :
    (stableImageKernelTower γ).IsSequentialMittagLeffler :=
  stableImageKernelTower_isMittagLeffler_of_finite γ finiteStages

private theorem restriction_eq_twice : stableImageConeRestriction γ constantCone = twice :=
  Category.id_comp twice

private def triple : M ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun x => 3 * x
    map_zero' := by simp
    map_add' := by intros; simp [mul_add] }

private theorem triple_restriction : triple ≫ stableImageConeRestriction γ constantCone = 0 := by
  rw [restriction_eq_twice]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change (3 : ZMod 6) * x + 3 * x = 0
  rw [← add_mul]
  norm_num

private def tripleKernel : M ⟶ kernel (stableImageConeRestriction γ constantCone) :=
  kernel.lift _ triple triple_restriction

private theorem tripleKernel_ι :
    tripleKernel ≫ kernel.ι (stableImageConeRestriction γ constantCone) = triple :=
  kernel.lift_ι _ _ _

private def kernelLimitIso : kernel (stableImageConeRestriction γ constantCone) ≅
    limit (stableImageKernelTower γ) :=
  stableImageKernelLimitIso γ constantCone constantConeIsLimit

private def limitClass : ↥(limit (stableImageKernelTower γ)) :=
  kernelLimitIso.hom (tripleKernel (1 : ZMod 6))

example : (stableImageKernelTower γ).IsSequentialMittagLeffler := kernelMittagLeffler

example : ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
    ((stableImageKernelTower γ) ⋙ forget AddCommGrpCat).eventualRange (op 0) =
      Set.range ((stableImageKernelTower γ).map (homOfLE (Nat.zero_le R)).op) :=
  stableImageKernelTower_attainedRange γ kernelMittagLeffler

example : ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
    Set.range (stableImageKernelConeEdge γ constantCone) =
      Set.range ((stableImageKernelTower γ).map (homOfLE (Nat.zero_le R)).op ≫
        kernel.ι (γ.app (op 0))) := by
  obtain ⟨N, hN⟩ := stableImageKernelTower_attainedRange γ kernelMittagLeffler
  exact ⟨N, fun R hR => stableImageKernelConeEdge_range γ constantCone
    constantConeIsLimit kernelMittagLeffler R (hN R hR)⟩

example : IsLimit (stableImageKernelCone γ constantCone) :=
  stableImageKernelConeIsLimit γ constantCone constantConeIsLimit

example : tripleKernel (1 : ZMod 6) ≠ 0 := by
  intro h
  have he := congrArg (fun f : M ⟶ M => f (1 : ZMod 6)) tripleKernel_ι
  change kernel.ι (stableImageConeRestriction γ constantCone) (tripleKernel 1) = 3 at he
  rw [h, map_zero] at he
  exact (by decide : (0 : ZMod 6) ≠ 3) he

example : stableImageKernelConeEdge γ constantCone (tripleKernel (1 : ZMod 6)) = 3 := by
  have he := congrArg (fun f : M ⟶ M => f (1 : ZMod 6)) tripleKernel_ι
  simpa only [stableImageKernelConeEdge, constantCone, NatTrans.id_app,
    Category.comp_id] using he

example : kernel.ι (γ.app (op 0))
    (limit.π (stableImageKernelTower γ) (op 0) limitClass) = (3 : ZMod 6) := by
  have hfac : kernelLimitIso.hom ≫ limit.π (stableImageKernelTower γ) (op 0) ≫
      kernel.ι (γ.app (op 0)) = kernel.ι (stableImageConeRestriction γ constantCone) := by
    rw [stableImageKernelLimitIso_hom_π_assoc, stableImageKernelCone_π_ι]
    simp only [constantCone, NatTrans.id_app, Category.comp_id]
  have he := congrArg (fun f : kernel (stableImageConeRestriction γ constantCone) ⟶ M =>
    f (tripleKernel (1 : ZMod 6))) hfac
  have ht := congrArg (fun f : M ⟶ M => f (1 : ZMod 6)) tripleKernel_ι
  change kernel.ι (γ.app (op 0))
      (limit.π (stableImageKernelTower γ) (op 0) limitClass) =
        kernel.ι (stableImageConeRestriction γ constantCone) (tripleKernel 1) at he
  exact he.trans ht

example : limitClass ≠ 0 := by
  intro h
  have hx := congrArg (fun f : kernel (stableImageConeRestriction γ constantCone) ⟶
      kernel (stableImageConeRestriction γ constantCone) => f (tripleKernel (1 : ZMod 6)))
    kernelLimitIso.hom_inv_id
  change kernelLimitIso.inv limitClass = tripleKernel 1 at hx
  rw [h, map_zero] at hx
  have ht := congrArg (fun f : M ⟶ M => f (1 : ZMod 6)) tripleKernel_ι
  change kernel.ι (stableImageConeRestriction γ constantCone) (tripleKernel 1) = 3 at ht
  rw [← hx, map_zero] at ht
  exact (by decide : (0 : ZMod 6) ≠ 3) ht

example : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → IsIso (G.map (homOfLE (Nat.le_succ k)).op) := by
  apply finiteCoefficient_eventually_isIso_transition G
  · intro k
    infer_instance
  · intro k
    change Mono (𝟙 M)
    infer_instance

end FiniteTorsionStableImageTests
