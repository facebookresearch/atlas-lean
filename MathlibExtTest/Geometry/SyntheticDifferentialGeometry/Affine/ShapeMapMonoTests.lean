/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeMapMono
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.NormNum

/-! Localization at the polynomial variable gives a monic shape map without surjectivity. -/

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

noncomputable section

namespace ShapeMapMonoTest

private abbrev P := Polynomial ℝ
private abbrev S := Localization.Away (Polynomial.X : P)
private abbrev M := Submonoid.powers (Polynomial.X : P)
private abbrev A := CommAlgCat.of ℝ P
private abbrev B := CommAlgCat.of ℝ S
private abbrev T := CommAlgCat.of ℝ ℝ
private abbrev U : Locusᵒᵖ := op (op T)
private abbrev Tred := (reductionFunctor ℝ).obj T
private abbrev q : T ⟶ Tred := (reductionUnit ℝ).app T
private def f : A ⟶ B := ofHom (IsScalarTower.toAlgHom ℝ P S)
private def denom : M := ⟨Polynomial.X, ⟨1, pow_one _⟩⟩
private def reciprocal : S := IsLocalization.mk' S 1 denom

private instance : Epi f := by
  constructor
  intro Z g h he
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext M
  apply RingHom.ext
  intro p
  exact congrArg (fun k : A ⟶ Z ↦ k.hom p) he

example : ¬ Function.Surjective f.hom := by
  intro hs
  obtain ⟨p, hp⟩ := hs reciprocal
  have hi : Function.Injective (algebraMap P S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  have hprod : p * Polynomial.X = 1 := by
    apply hi
    rw [map_mul, map_one]
    change f.hom p * algebraMap P S Polynomial.X = 1
    rw [hp]
    exact (IsLocalization.mk'_spec S 1 denom).trans (map_one _)
  have hzero := congrArg (Polynomial.eval (0 : ℝ)) hprod
  simp at hzero

example : Mono (infinitesimalShape.map (uliftYoneda.{0}.map f.op)) := by
  apply (mono_shapeMap_uliftYoneda_iff f).2
  let : (reductionReflector ℝ).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (reductionAdjunction ℝ)
  infer_instance

private theorem inverts (z : ℝ) (hz : z ≠ 0) (m : M) :
    IsUnit (Polynomial.aeval z (m : P)) := by
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
  rw [← hn, map_pow, Polynomial.aeval_X]
  exact (isUnit_iff_ne_zero.mpr hz).pow n

private def point (z : ℝ) (hz : z ≠ 0) : B ⟶ Tred :=
  ofHom (q.hom.comp (IsLocalization.liftAlgHom (f := Polynomial.aeval z) (inverts z hz)))

private theorem point_X (z : ℝ) (hz : z ≠ 0) :
    (point z hz).hom (algebraMap P S Polynomial.X) = q.hom z := by
  have h : (IsLocalization.liftAlgHom (f := Polynomial.aeval z) (inverts z hz) : S →ₐ[ℝ] ℝ)
      (algebraMap P S Polynomial.X) = z :=
    (IsLocalization.lift_eq (inverts z hz) Polynomial.X).trans (Polynomial.aeval_X z)
  exact congrArg q.hom h

private abbrev shaped := infinitesimalShape.map (uliftYoneda.{0}.map f.op)

-- Read two distinct generalized elements of the actual shaped map on the coordinate `X`.
example : ((shaped.app U (ULift.up (point 2 (by norm_num)).op)).down.unop).hom Polynomial.X =
      q.hom 2 ∧
    ((shaped.app U (ULift.up (point 3 (by norm_num)).op)).down.unop).hom Polynomial.X =
      q.hom 3 := by
  change (point 2 (by norm_num)).hom (algebraMap P S Polynomial.X) = q.hom 2 ∧
    (point 3 (by norm_num)).hom (algebraMap P S Polynomial.X) = q.hom 3
  exact ⟨point_X 2 (by norm_num), point_X 3 (by norm_num)⟩

example : q.hom (2 : ℝ) ≠ q.hom 3 := by
  have hq : Function.Injective q.hom := by
    intro x y h
    have hi := (ConcreteCategory.bijective_of_isIso q).1
    exact hi h
  exact fun he ↦ (by norm_num : (2 : ℝ) ≠ 3) (hq he)

-- The inclusion of the constants collapses distinct polynomial evaluations after shape.
private def k : T ⟶ A := ofHom (Algebra.ofId ℝ P)
private def ev (z : ℝ) : A ⟶ Tred := ofHom (q.hom.comp (Polynomial.aeval z))

example : ¬ Mono (infinitesimalShape.map (uliftYoneda.{0}.map k.op)) := by
  intro h
  let α := infinitesimalShape.map (uliftYoneda.{0}.map k.op)
  have hi := (CategoryTheory.mono_iff_injective (α.app U)).mp
    ((NatTrans.mono_iff_mono_app α).mp h U)
  have hc : k ≫ ev 2 = k ≫ ev 3 := by
    apply CommAlgCat.hom_ext
    exact Subsingleton.elim _ _
  have he : α.app U (ULift.up (ev 2).op) = α.app U (ULift.up (ev 3).op) := by
    change ULift.up (k ≫ ev 2).op = ULift.up (k ≫ ev 3).op
    rw [hc]
  have hX := congrArg (fun z ↦ z.down.unop.hom Polynomial.X) (hi he)
  change q.hom (Polynomial.aeval (2 : ℝ) Polynomial.X) =
    q.hom (Polynomial.aeval (3 : ℝ) Polynomial.X) at hX
  rw [Polynomial.aeval_X, Polynomial.aeval_X] at hX
  exact (by norm_num : (2 : ℝ) ≠ 3) ((ConcreteCategory.bijective_of_isIso q).1 hX)

end ShapeMapMonoTest
