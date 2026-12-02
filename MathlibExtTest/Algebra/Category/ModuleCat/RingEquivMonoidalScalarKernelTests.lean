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

import MathlibExt.Algebra.Category.ModuleCat.RingEquivTensor
import MathlibExt.CategoryTheory.Linear.ScalarDetection
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Prod
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Monoidal scalar transport and a scalar-detected split kernel

The first fixture swaps the two factors of the ring ℤ × ℤ. Its restriction functor has a
nonidentity scalar action, while its monoidal tensor map preserves a nonzero pure tensor.
The second fixture uses d(x,y) = 2y on ℤ × ℤ. Its kernel is detected by the first summand of a
finite split decomposition: the complementary scalar 2 is monic, and both the differential
and the distinguished kernel class are nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct BigOperators ZeroObject

namespace ModuleCat.RingEquivMonoidalScalarKernelTests

private abbrev R := ℤ × ℤ
private abbrev swap : R ≃+* R := RingEquiv.prodComm
private abbrev M : ModuleCat R := ModuleCat.of R R
private abbrev F := ModuleCat.restrictScalars swap.toRingHom

private def tensorPoint : (F.obj M) ⊗[R] (F.obj M) :=
  (show F.obj M from ((1, 0) : R)) ⊗ₜ[R] (show F.obj M from ((2, 3) : R))

example : swap ((2, 3) : R) = ((3, 2) : R) := rfl

example : swap ((2, 3) : R) ≠ ((2, 3) : R) := by
  intro h
  have := congrArg Prod.fst h
  norm_num [swap, RingEquiv.prodComm] at this

example : ((2, 3) : R) • (show F.obj M from ((1, 0) : R)) = ((3, 0) : R) := by
  change ((3, 2) : R) * ((1, 0) : R) = ((3, 0) : R)
  norm_num

example : IsIso (Functor.LaxMonoidal.μ F M M) :=
  ModuleCat.restrictScalarsTensorIsIsoOfRingEquiv swap M M

example : IsIso (Functor.LaxMonoidal.ε F) :=
  ModuleCat.restrictScalarsUnitIsIsoOfRingEquiv swap

example : F.Monoidal := ModuleCat.restrictScalarsMonoidalOfRingEquiv swap

example : Functor.LaxMonoidal.ε F ((2, 3) : R) = ((3, 2) : R) := by
  exact ModuleCat.restrictScalars_η swap.toRingHom ((2, 3) : R)

example : TensorProduct.lid R R (Functor.LaxMonoidal.μ F M M tensorPoint) =
    ((2, 0) : R) := by
  rw [← ModuleCat.restrictScalarsTensorIsoOfRingEquiv_hom_eq_μ swap M M]
  unfold tensorPoint
  erw [ModuleCat.RingEquivUniverse.tensorIso_hom_tmul, TensorProduct.lid_tmul]
  change ((1, 0) : R) * ((2, 3) : R) = ((2, 0) : R)
  norm_num

example : Functor.LaxMonoidal.μ F M M tensorPoint ≠ 0 := by
  intro h
  have hh := congrArg (TensorProduct.lid R R) h
  rw [show TensorProduct.lid R R (Functor.LaxMonoidal.μ F M M tensorPoint) =
      ((2, 0) : R) by
    rw [← ModuleCat.restrictScalarsTensorIsoOfRingEquiv_hom_eq_μ swap M M]
    unfold tensorPoint
    erw [ModuleCat.RingEquivUniverse.tensorIso_hom_tmul, TensorProduct.lid_tmul]
    change ((1, 0) : R) * ((2, 3) : R) = ((2, 0) : R)
    norm_num] at hh
  erw [map_zero] at hh
  have := congrArg Prod.fst hh
  norm_num at this

example : TensorProduct.lid R R
    ((ModuleCat.restrictScalarsTensoringLeftIsoOfRingEquiv swap M).hom.app M tensorPoint) =
      ((2, 0) : R) := by
  change TensorProduct.lid R R
    ((ModuleCat.RingEquivUniverse.tensorIso.{0, 0, 0} swap M M).hom tensorPoint) = _
  unfold tensorPoint
  erw [ModuleCat.RingEquivUniverse.tensorIso_hom_tmul, TensorProduct.lid_tmul]
  change ((1, 0) : R) * ((2, 3) : R) = ((2, 0) : R)
  norm_num

private abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ
private abbrev X : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

private def summand : ℕ → ModuleCat ℤ
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

private def inclusion : (j : ℕ) → summand j ⟶ X
  | 0 => ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  | 1 => ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
  | _ + 2 => 0

private def projection : (j : ℕ) → X ⟶ summand j
  | 0 => ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  | 1 => ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  | _ + 2 => 0

private lemma split (j : ℕ) : inclusion j ≫ projection j = 𝟙 (summand j) := by
  cases j with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  | succ j =>
    cases j with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
    | succ j => exact (isZero_zero (ModuleCat ℤ)).eq_of_src _ _

private lemma cross (j k : ℕ) (hne : j ≠ k) : inclusion j ≫ projection k = 0 := by
  cases j with
  | zero =>
    cases k with
    | zero => exact False.elim (hne rfl)
    | succ k =>
      cases k with
      | zero =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      | succ k => simp [projection]
  | succ j =>
    cases j with
    | zero =>
      cases k with
      | zero =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      | succ k =>
        cases k with
        | zero => exact False.elim (hne rfl)
        | succ k => simp [projection]
    | succ j => simp [inclusion]

private lemma support (j : ℕ) (hj : 1 < j) : projection j = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => omega
    | succ j => rfl

private lemma decomposition :
    (∑ j : Fin (1 + 1), projection j.val ≫ inclusion j.val) = 𝟙 X := by
  rw [Fin.sum_univ_two]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.1, 0) + (0, x.2) = x
  simp

private def d : X ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • LinearMap.snd ℤ ℤ ℤ)
private def m : Z ⟶ X := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
private def weight : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | _ + 2 => 0

private lemma weighted (j : ℕ) (hj : j ≤ 1) :
    inclusion j ≫ d ≫ m = weight j • inclusion j := by
  cases j with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (0, (2 : ℤ) • (0 : ℤ)) = (0 : ℤ) • (x, 0)
    simp
  | succ j =>
    cases j with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ℤ at x
      change ((0 : ℤ), (2 : ℤ) * x) = ((2 : ℤ) * (0 : ℤ), (2 : ℤ) * x)
      simp
    | succ j => omega

private lemma complementaryRegular (j : ℕ) (hj : j ≤ 1) (hne : j ≠ 0) :
    Mono (weight j • 𝟙 (summand j)) := by
  have hj' : j = 1 := by omega
  subst j
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  change ℤ at x y
  change (2 : ℤ) * x = (2 : ℤ) * y at h
  exact mul_left_cancel₀ (M₀ := ℤ) (by decide : (2 : ℤ) ≠ 0) h

private lemma distinguishedZero : inclusion 0 ≫ d = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • (0 : ℤ) = 0
  simp

private def kernelIso : Z ≅ kernel d :=
  finiteSplitScalarKernelIso summand inclusion projection split cross 1 support decomposition
    d m weight weighted 0 complementaryRegular distinguishedZero

example : d ((3, 5) : ℤ × ℤ) = (10 : ℤ) := by
  change (2 : ℤ) * (5 : ℤ) = (10 : ℤ)
  norm_num

example : d ≠ 0 := by
  intro h
  have hh := ConcreteCategory.congr_hom h ((0, 1) : ℤ × ℤ)
  change (2 : ℤ) • (1 : ℤ) = 0 at hh
  norm_num at hh

example : kernelIso.hom ≫ kernel.ι d = inclusion 0 :=
  finiteSplitScalarKernelIso_hom_ι summand inclusion projection split cross 1 support
    decomposition d m weight weighted 0 complementaryRegular distinguishedZero

example : kernel.ι d (kernelIso.hom (7 : ℤ)) = ((7, 0) : ℤ × ℤ) := by
  have h := finiteSplitScalarKernelIso_hom_ι summand inclusion projection split cross 1 support
    decomposition d m weight weighted 0 complementaryRegular distinguishedZero
  exact ConcreteCategory.congr_hom h (7 : ℤ)

example : kernelIso.hom (7 : ℤ) ≠ 0 := by
  intro h
  have hh : (7 : ℤ) = 0 :=
    (ModuleCat.mono_iff_injective kernelIso.hom).mp inferInstance
      (h.trans kernelIso.hom.hom.map_zero.symm)
  norm_num at hh

example : kernelIso.inv (kernelIso.hom (7 : ℤ)) = (7 : ℤ) :=
  ConcreteCategory.congr_hom kernelIso.hom_inv_id (7 : ℤ)

example : inclusion 0 ≫ projection 1 = 0 := by
  letI := complementaryRegular 1 (by omega) (by omega)
  exact finiteSplit_projection_zero_of_annihilated_map summand inclusion projection split cross
    1 support decomposition d m weight weighted (inclusion 0) distinguishedZero 1

end ModuleCat.RingEquivMonoidalScalarKernelTests
