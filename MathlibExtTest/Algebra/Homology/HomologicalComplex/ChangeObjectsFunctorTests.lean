/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ChangeObjects
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.LinearAlgebra.Prod
public meta import Mathlib.Tactic.NormNum

/-!
# Nonidentity coordinate changes of complex-valued functors

The loop differential sends (x,y) to (0,x), and the chain map sends (x,y) to (x,x+y).
Changing coordinates by (x,y) -> (2x,3y) sends the vector (2,0) to differential value (0,3)
and chain-map value (2,3). Reversing the conjugation would give second coordinate 4/3.
The native functor copy and its natural isomorphism retain these actual components.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.ChangeObjectsFunctor

private abbrev MC := ModuleCat.{0} ℚ
private abbrev V := ModuleCat.of ℚ (ℚ × ℚ)
private abbrev c := ComplexShape.refl Unit

private def d : V ⟶ V := ModuleCat.ofHom
  ((LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))

private def K : HomologicalComplex MC c where
  X _ := V
  d _ _ := d
  shape _ _ hn := False.elim (hn (Subsingleton.elim _ _))
  d_comp_d' _ _ _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rcases x with ⟨a, b⟩
    rfl

private def f : K ⟶ K where
  f _ := 𝟙 V + d
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rcases x with ⟨a, b⟩
    change (0, a + 0) = (0 + 0, a + 0)
    simp only [zero_add, add_zero]

private def u2 : ℚˣ := Units.mk0 2 (by norm_num)
private def u3 : ℚˣ := Units.mk0 3 (by norm_num)
private def diagonal : (ℚ × ℚ) ≃ₗ[ℚ] ℚ × ℚ :=
  (LinearEquiv.smulOfUnit (M := ℚ) u2).prodCongr
    (LinearEquiv.smulOfUnit (M := ℚ) u3)
private def eV : V ≅ V := LinearEquiv.toModuleIso diagonal

private def F : WalkingParallelPair ⥤ HomologicalComplex MC c := parallelPair f f

private def e (A : WalkingParallelPair) (i : Unit) : (F.obj A).X i ≅ V := by
  cases A <;> exact eV

private def changed := HomologicalComplex.changeObjectsFunctor F (fun _ _ => V) e
private def comparison := HomologicalComplex.changeObjectsFunctorIso F (fun _ _ => V) e

private theorem diagonal_apply (a b : ℚ) : diagonal (a, b) = (2 * a, 3 * b) := rfl

private theorem diagonal_inverse (a b : ℚ) :
    diagonal.symm (a, b) = (a / 2, b / 3) := by
  change ((↑u2⁻¹ : ℚ) * a, (↑u3⁻¹ : ℚ) * b) = _
  simp only [u2, u3, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv, mul_comm]

example : eV.hom.hom (1, 1) = (2, 3) := by
  change diagonal (1, 1) = (2, 3)
  rw [diagonal_apply]
  norm_num

example : eV.hom ≠ 𝟙 V := by
  intro h
  have hp := ConcreteCategory.congr_hom h (1, 1)
  change diagonal (1, 1) = (1, 1) at hp
  rw [diagonal_apply] at hp
  norm_num at hp

example : (((changed.obj WalkingParallelPair.zero).d () ()).hom (2, 0)) = (0, 3) := by
  change diagonal (d.hom (diagonal.symm (2, 0))) = _
  rw [diagonal_inverse]
  change ((2 : ℚ) * 0, (3 : ℚ) * (2 / 2)) = (0, 3)
  norm_num

example : (((changed.map WalkingParallelPairHom.left).f ()).hom (2, 0)) = (2, 3) := by
  change diagonal ((𝟙 V + d).hom (diagonal.symm (2, 0))) = _
  rw [diagonal_inverse]
  change ((2 : ℚ) * (2 / 2 + 0), (3 : ℚ) * (0 / 3 + 2 / 2)) = (2, 3)
  norm_num

example : diagonal.symm (d.hom (diagonal (2, 0))) = (0, (4 : ℚ) / 3) := by
  rw [diagonal_apply]
  change diagonal.symm (0, (2 : ℚ) * 2) = _
  rw [diagonal_inverse]
  norm_num

example : (((changed.obj WalkingParallelPair.zero).d () ()).hom (2, 0)).2 ≠ (4 : ℚ) / 3 := by
  change (diagonal (d.hom (diagonal.symm (2, 0)))).2 ≠ _
  rw [diagonal_inverse]
  change (3 : ℚ) * (2 / 2) ≠ (4 : ℚ) / 3
  norm_num

example : ((comparison.hom.app WalkingParallelPair.zero).f ()).hom (1, 1) = (2, 3) := by
  change diagonal (1, 1) = (2, 3)
  rw [diagonal_apply]
  norm_num

example : ((comparison.inv.app WalkingParallelPair.one).f ()).hom (2, 3) = (1, 1) := by
  change diagonal.symm (2, 3) = _
  rw [diagonal_inverse]
  norm_num

example : F.map WalkingParallelPairHom.left ≫ comparison.hom.app WalkingParallelPair.one =
    comparison.hom.app WalkingParallelPair.zero ≫ changed.map WalkingParallelPairHom.left :=
  comparison.hom.naturality WalkingParallelPairHom.left

end MathlibExtTest.ChangeObjectsFunctor
