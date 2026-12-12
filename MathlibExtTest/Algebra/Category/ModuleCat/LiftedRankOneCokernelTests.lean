/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.LiftedRankOneCokernel
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Int.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# A coefficient quotient with scalar universe one and coefficient universe zero

Scalars are integer-valued functions on small types, acting on the integers
by evaluation at Unit. The actual source map is multiplication by three.
Its concrete quotient has distinct nonzero classes of one and two. The
nonidentity coefficient map multiplication by two reads the second class;
multiplication by three annihilates the first class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace LiftedRankOneCokernelTests

private abbrev LargeScalars : Type 1 := Type → ℤ

private instance coefficientModule : Module LargeScalars ℤ :=
  Module.compHom ℤ (Pi.evalRingHom (fun _ : Type => ℤ) Unit)

private abbrev M : ModuleCat.{0} LargeScalars := ModuleCat.of LargeScalars ℤ

private def three : M ⟶ M := (3 : ℤ) • 𝟙 M
private def two : M ⟶ M := (2 : ℤ) • 𝟙 M

private lemma three_apply (x : ℤ) : three.hom x = 3 * x := by
  simp only [three, ModuleCat.hom_zsmul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, zsmul_eq_mul]

private lemma two_apply (x : ℤ) : two.hom x = 2 * x := by
  simp only [two, ModuleCat.hom_zsmul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, zsmul_eq_mul]

private abbrev Q : ModuleCat.{0} LargeScalars := (ModuleCat.cokernelCocone three).pt
private def q₁ : Q := three.hom.range.mkQ (1 : ℤ)
private def q₂ : Q := three.hom.range.mkQ (2 : ℤ)

private lemma q₁_ne_zero : q₁ ≠ 0 := by
  intro h
  change (Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ three.hom.range) = 0 at h
  have hm := (Submodule.Quotient.mk_eq_zero
    (p := three.hom.range) (x := (1 : ℤ))).mp h
  obtain ⟨x, hx⟩ := hm
  have hx' : (3 : ℤ) * x = 1 := by simpa only [three_apply] using hx
  omega

private def h₁ : (ModuleCat.liftedRankOneHomFunctor LargeScalars).obj M :=
  (ModuleCat.liftedRankOneHomLinearEquiv LargeScalars M).symm (ULift.up (1 : ℤ))

private lemma h₁_unit : (h₁.hom (ULift.up (1 : LargeScalars))).down = (1 : ℤ) := by
  simp only [h₁, ModuleCat.liftedRankOneHomLinearEquiv_symm_apply, one_smul]

-- The actual canonical cokernel class survives, with its concrete unit reader.
example :
    (cokernel.π ((ModuleCat.liftedRankOneHomFunctor LargeScalars).map three)).hom h₁ ≠ 0 := by
  intro h
  have hp := ModuleCat.liftedRankOneCokernelChart_π_unit LargeScalars three h₁
  have hz := congrArg
    (fun x : cokernel ((ModuleCat.liftedRankOneHomFunctor LargeScalars).map three) =>
      ((((ModuleCat.liftedRankOneCokernelChart LargeScalars three).hom).hom x).hom
        (ULift.up (1 : LargeScalars))).down) h
  have hq : q₁ = 0 := by
    calc
      q₁ = (((cokernel.π ((ModuleCat.liftedRankOneHomFunctor LargeScalars).map three) ≫
        (ModuleCat.liftedRankOneCokernelChart LargeScalars three).hom).hom h₁).hom
          (ULift.up (1 : LargeScalars))).down := by
            simpa only [q₁, h₁_unit] using hp.symm
      _ = 0 := by
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, map_zero,
          ModuleCat.hom_zero, LinearMap.zero_apply] using hz
  exact q₁_ne_zero hq

-- Multiplication by two is read through the actual mapped native projection.
example :
    ((((ModuleCat.liftedRankOneCokernelCofork LargeScalars three).π).hom
      (((ModuleCat.liftedRankOneHomFunctor LargeScalars).map two).hom h₁)).hom
        (ULift.up (1 : LargeScalars))).down = q₂ := by
  simp only [ModuleCat.liftedRankOneCokernelCofork_π_apply,
    ModuleCat.liftedRankOneHomFunctor_map_apply, h₁_unit, two_apply, q₂]

example : q₂ ≠ 0 := by
  intro h
  change (Submodule.Quotient.mk (2 : ℤ) : ℤ ⧸ three.hom.range) = 0 at h
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero
    (p := three.hom.range) (x := (2 : ℤ))).mp h
  have hx' : (3 : ℤ) * x = 2 := by simpa only [three_apply] using hx
  omega

example : q₂ ≠ q₁ := by
  intro h
  apply q₁_ne_zero
  calc
    q₁ = three.hom.range.mkQ ((2 : ℤ) - 1) := rfl
    _ = q₂ - q₁ := map_sub three.hom.range.mkQ 2 1
    _ = 0 := by rw [h, sub_self]

-- The noninvertible source coefficient map annihilates that nonzero class.
example :
    ((ModuleCat.liftedRankOneCokernelCofork LargeScalars three).π).hom
      (((ModuleCat.liftedRankOneHomFunctor LargeScalars).map three).hom h₁) = 0 := by
  have hc := (ModuleCat.liftedRankOneCokernelCofork LargeScalars three).condition
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using
      congrArg
        (fun f : (ModuleCat.liftedRankOneHomFunctor LargeScalars).obj M ⟶
          (ModuleCat.liftedRankOneCokernelCofork LargeScalars three).pt => f.hom h₁) hc

end LiftedRankOneCokernelTests
