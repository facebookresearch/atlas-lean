/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.FGProjectiveCat.Basic
import MathlibExt.CategoryTheory.ExactCategory.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Data.Matrix.Basis
meta import Mathlib.Tactic.NormNum

/-!
# Finite projective split sequences over a noncommutative ring

The regular module over M₂(ℤ) and its rank-two product are finite projective. Their coordinate
inclusion/projection sequence has an explicit splitting and is admissible in the split exact
category. The fully faithful inclusion into all modules is exact and sends it to a short exact
sequence with the original coordinates.

Right multiplication by E₀₁ is a genuine left-linear map. It takes E₁₀ to E₁₁; left
multiplication would give E₀₀. The tests also consume binary biproduct and essentially-small
instances, without asserting categorical projectivity inside the finite-projective category.
-/

set_option autoImplicit false
noncomputable section

universe w

open CategoryTheory CategoryTheory.Limits CategoryTheory.ExactCategory

namespace MathlibExtTest.FiniteProjectiveSplit

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev A := FGProjectiveCat.of (R := R) R
private abbrev B := FGProjectiveCat.of (R := R) (R × R)
private abbrev F : FGProjectiveCat R ⥤ ModuleCat R := FGProjectiveCat.toModuleCat

private abbrev includeFirst : A ⟶ B :=
  FGProjectiveCat.ofHom (LinearMap.inl R R R)
private abbrev projectSecond : B ⟶ A :=
  FGProjectiveCat.ofHom (LinearMap.snd R R R)
private abbrev retractFirst : B ⟶ A :=
  FGProjectiveCat.ofHom (LinearMap.fst R R R)
private abbrev includeSecond : A ⟶ B :=
  FGProjectiveCat.ofHom (LinearMap.inr R R R)

private abbrev sequence : ShortComplex (FGProjectiveCat R) :=
  ShortComplex.mk includeFirst projectSecond (by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

private abbrev splitting : sequence.Splitting where
  r := retractFirst
  s := includeSecond
  f_r := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  s_g := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  id := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1 + 0, 0 + x.2) = x
    exact Prod.ext (add_zero _) (zero_add _)

private instance : F.IsExact :=
  ExactCategory.isExact_splitSource F

private lemma admissible : IsAdmissibleExact sequence :=
  ExactCategory.isAdmissibleExact_of_splitting splitting

private abbrev e01 : R := Matrix.single 0 1 1
private abbrev e10 : R := Matrix.single 1 0 1
private abbrev e11 : R := Matrix.single 1 1 1
private abbrev e00 : R := Matrix.single 0 0 1

private abbrev rightE01Linear : R →ₗ[R] R where
  toFun x := x * e01
  map_add' x y := add_mul x y e01
  map_smul' r x := mul_assoc r x e01

private abbrev rightE01 : A ⟶ A := FGProjectiveCat.ofHom rightE01Linear

private lemma right_product : e10 * e01 = e11 := by
  simp only [e10, e01, e11, Matrix.single_mul_single_same, one_mul]

private lemma reversed_product : e01 * e10 = e00 := by
  simp only [e10, e01, e00, Matrix.single_mul_single_same, one_mul]

private lemma e11_ne_e00 : e11 ≠ e00 := by
  intro h
  have hv := congrArg (fun m : R => m 1 1) h
  norm_num [e11, e00, Matrix.single] at hv

example : Module.Finite R A := inferInstance

example : Module.Projective R A := inferInstance

example : Module.Finite R B := inferInstance

example : Module.Projective R B := inferInstance

example : HasBinaryBiproducts (FGProjectiveCat R) := inferInstance

example : EssentiallySmall.{0} (FGProjectiveCat R) := inferInstance

example : Projective (F.obj A) := by
  change Projective (ModuleCat.of R R)
  exact ModuleCat.projective_of_free (Module.Basis.singleton Unit R)

example : IsAdmissibleExact sequence := admissible

example : sequence.ShortExact := splitting.shortExact

example : F.IsExact := inferInstance

example : IsAdmissibleExact (sequence.map F) :=
  CategoryTheory.Functor.map_admissibleExact F sequence admissible

example : (sequence.map F).ShortExact := (splitting.map F).shortExact

example (x : R) : includeFirst.hom.hom x = (x, 0) := rfl

example (x y : R) : projectSecond.hom.hom (x, y) = y := rfl

example (x y : R) : retractFirst.hom.hom (x, y) = x := rfl

example (x : R) : includeSecond.hom.hom x = (0, x) := rfl

example : (F.map rightE01).hom e10 = e11 := right_product

example : (F.map rightE01).hom e10 ≠ e01 * e10 := by
  change e10 * e01 ≠ e01 * e10
  rw [right_product, reversed_product]
  exact e11_ne_e00

example : (sequence.map F).f.hom e10 = (e10, 0) := rfl

example : (sequence.map F).g.hom (e01, e10) = e10 := rfl

example : (𝟭 (ModuleCat R)).IsExact :=
  (CategoryTheory.Functor.isExact_iff_preservesFiniteLimits_and_colimits _).mpr
    ⟨inferInstance, inferInstance⟩

example : (𝟭 (ModuleCat.{w} R)).IsExact ↔
    CategoryTheory.exactFunctor (ModuleCat.{w} R) (ModuleCat.{w} R)
      (𝟭 (ModuleCat.{w} R)) := by
  exact CategoryTheory.Functor.isExact_iff_exactFunctor
    (C := ModuleCat.{w} R) (D := ModuleCat.{w} R) (𝟭 (ModuleCat.{w} R))

end MathlibExtTest.FiniteProjectiveSplit
