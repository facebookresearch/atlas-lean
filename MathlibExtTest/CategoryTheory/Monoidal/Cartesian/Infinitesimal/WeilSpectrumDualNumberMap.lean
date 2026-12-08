/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum

/-!
The augmentation-preserving endomorphism `ε ↦ 2ε` of the integer dual numbers
induces a nonidentity map on the native relative spectrum. The two input values
and their pullback along the Boolean flip are read on the original disk coordinate.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumDualNumberMapTests

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev W := DualNumber ℤ
private abbrev D := firstOrderInfinitesimals (C := Type) W
private abbrev diskCoord := firstOrderInfinitesimals.ι (C := Type) W

private def scalars : ℤ →+* (𝟙_ (Type 0) ⟶ W) where
  toFun a := ↾fun _ ↦ algebraMap ℤ W a
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap ℤ W)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap ℤ W)
  map_add' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_add (algebraMap ℤ W) a b
  map_mul' a b := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap ℤ W) a b

private abbrev representation := dualNumberRepresentableBy scalars
private def doubleLinear : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
private def double : W →ₐ[ℤ] W := TrivSqZeroExt.map doubleLinear
private abbrev spectrumDouble : D ⟶ D := WeilSpectrum.map representation representation double
private abbrev augmentation : W →ₐ[ℤ] ℤ := TrivSqZeroExt.fstHom ℤ ℤ ℤ

private theorem doubleLinear_value (z : ℤ) : doubleLinear z = z + z := by
  simp only [doubleLinear, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, two_mul]

private theorem double_eps : double DualNumber.eps = DualNumber.eps + DualNumber.eps := by
  change TrivSqZeroExt.map doubleLinear (TrivSqZeroExt.inr 1) = _
  rw [TrivSqZeroExt.map_inr, doubleLinear_value]
  rfl

example : augmentation.comp double = augmentation := by
  apply AlgHom.ext
  intro x
  exact TrivSqZeroExt.fst_map doubleLinear x

/-- The actual augmented map is not invertible: its second component is always even. -/
example : ¬Function.Surjective double := by
  intro h
  obtain ⟨x, hx⟩ := h DualNumber.eps
  have h' := congrArg TrivSqZeroExt.snd hx
  change TrivSqZeroExt.snd (TrivSqZeroExt.map doubleLinear x) =
    TrivSqZeroExt.snd (DualNumber.eps : W) at h'
  rw [TrivSqZeroExt.snd_map, doubleLinear_value, DualNumber.snd_eps] at h'
  omega

private theorem spectrum_coord : spectrumDouble ≫ diskCoord = diskCoord + diskCoord := by
  let := PolynomialLocus.scalarAlgebra W scalars D
  change representation.homEquiv.symm ((representation.homEquiv (𝟙 D)).comp double) ≫ diskCoord = _
  rw [dualNumber_homEquiv_symm_ι]
  change (representation.homEquiv (𝟙 D) : PointHom scalars W D) (double DualNumber.eps) = _
  have h : (representation.homEquiv (𝟙 D) : PointHom scalars W D) DualNumber.eps = diskCoord :=
    (dualNumber_homEquiv_eps scalars (𝟙 D)).trans (Category.id_comp _)
  exact (congrArg (representation.homEquiv (𝟙 D)) double_eps).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) h h))

private def coeff (b : Bool) : ℤ := if b then 5 else -3
private def values : Bool ⟶ W := ↾fun b ↦ TrivSqZeroExt.inr (coeff b)
private theorem square_zero : values * values = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change TrivSqZeroExt.inr (coeff b) * TrivSqZeroExt.inr (coeff b) = (0 : W)
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _

private def point : Bool ⟶ D := firstOrderInfinitesimals.lift values square_zero
private def flip : Bool ⟶ Bool := ↾Bool.not
private theorem point_coord : point ≫ diskCoord = values := firstOrderInfinitesimals.lift_ι _ _

private theorem input_read (b : Bool) :
    TrivSqZeroExt.snd (((representation.homEquiv point : PointHom scalars W Bool)
      DualNumber.eps) b) = coeff b := by
  rw [dualNumber_homEquiv_eps, point_coord]
  rfl

private theorem output_read {T : Type} (x : T ⟶ D) (t : T) :
    TrivSqZeroExt.snd ((x ≫ spectrumDouble ≫ diskCoord) t) =
      TrivSqZeroExt.snd ((x ≫ diskCoord) t) + TrivSqZeroExt.snd ((x ≫ diskCoord) t) := by
  rw [spectrum_coord, AddMonObj.comp_add]
  rfl

private theorem point_read (b : Bool) :
    TrivSqZeroExt.snd ((point ≫ spectrumDouble ≫ diskCoord) b) = coeff b + coeff b := by
  rw [output_read, point_coord]
  rfl

example : TrivSqZeroExt.snd (((representation.homEquiv point : PointHom scalars W Bool)
      DualNumber.eps) false) = -3 ∧
    TrivSqZeroExt.snd (((representation.homEquiv point : PointHom scalars W Bool)
      DualNumber.eps) true) = 5 ∧
    TrivSqZeroExt.snd ((point ≫ spectrumDouble ≫ diskCoord) false) = -6 ∧
    TrivSqZeroExt.snd ((point ≫ spectrumDouble ≫ diskCoord) true) = 10 := by
  rw [input_read, input_read, point_read, point_read]
  decide

private theorem flip_read (b : Bool) :
    TrivSqZeroExt.snd (((representation.homEquiv (flip ≫ point ≫ spectrumDouble) :
      PointHom scalars W Bool) DualNumber.eps) b) = coeff (!b) + coeff (!b) := by
  rw [dualNumber_homEquiv_eps, Category.assoc]
  change TrivSqZeroExt.snd ((point ≫ spectrumDouble ≫ diskCoord) (!b)) = _
  exact point_read (!b)

example : TrivSqZeroExt.snd (((representation.homEquiv
      (flip ≫ point ≫ spectrumDouble) : PointHom scalars W Bool) DualNumber.eps) false) = 10 ∧
    TrivSqZeroExt.snd (((representation.homEquiv
      (flip ≫ point ≫ spectrumDouble) : PointHom scalars W Bool) DualNumber.eps) true) = -6 :=
  ⟨(flip_read false).trans (by decide), (flip_read true).trans (by decide)⟩

/-- A supplied native point with odd coordinate at `true` has no preimage. -/
example : ¬∃ x : Bool ⟶ D, x ≫ spectrumDouble = point := by
  rintro ⟨x, hx⟩
  have h := congrArg (fun y : Bool ⟶ D ↦ TrivSqZeroExt.snd ((y ≫ diskCoord) true)) hx
  change TrivSqZeroExt.snd (((x ≫ spectrumDouble) ≫ diskCoord) true) =
    TrivSqZeroExt.snd ((point ≫ diskCoord) true) at h
  rw [Category.assoc, output_read, point_coord] at h
  change _ + _ = 5 at h
  omega

example : (basepoint representation augmentation ≫ spectrumDouble ≫ diskCoord) PUnit.unit = 0 := by
  rw [spectrum_coord, AddMonObj.comp_add]
  have h : basepoint representation augmentation ≫ diskCoord =
      (0 : 𝟙_ (Type 0) ⟶ W) := by
    have hunit : toUnit (𝟙_ (Type 0)) = 𝟙 _ := toUnit_unique _ _
    have ha := homEquiv_basepoint representation augmentation (𝟙_ (Type 0))
    rw [hunit, Category.id_comp] at ha
    rw [← dualNumber_homEquiv_eps scalars, ha]
    rfl
  rw [h, add_zero]
  rfl

end WeilSpectrumDualNumberMapTests
