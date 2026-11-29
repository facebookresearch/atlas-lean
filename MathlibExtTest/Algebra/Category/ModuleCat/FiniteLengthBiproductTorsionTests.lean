/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.FiniteLengthProducts
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Actual finite-length biproduct and splitting coordinates

The factors are ZMod 6-op and ZMod 10-op over the opposite integers. Both are finite-length
and nonflat. The source point is the sum of the actual mapped left and right unit inclusions,
before applying any biproduct comparison. Its projections are one and one; the diagonal
coefficient maps two and three give two and three in the respective different carriers.

The native finite-length category supplies product, coproduct and biproduct inference.
The inclusion's canonical comparison is checked in both directions on genuine unit inputs,
and the mapped native splitting gives an actual short-exact sequence of modules.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open MulOpposite

namespace FiniteLengthBiproductTorsionTests

private abbrev R := ℤᵐᵒᵖ
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev B := (ZMod 10)ᵐᵒᵖ
private instance : Algebra R A := (Int.castRingHom (ZMod 6)).op.toAlgebra
private instance : Module R A := Algebra.toModule
private instance : Algebra R B := (Int.castRingHom (ZMod 10)).op.toAlgebra
private instance : Module R B := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev CA : C := ModuleCat.of R A
private abbrev CB : C := ModuleCat.of R B
private theorem finiteA : IsFiniteLength R CA := by
  let : Finite CA := Finite.of_injective (fun x : CA => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R CA, isArtinian_of_finite (R := R) (M := CA)⟩
private theorem finiteB : IsFiniteLength R CB := by
  let : Finite CB := Finite.of_injective (fun x : CB => x.unop) MulOpposite.unop_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite R CB, isArtinian_of_finite (R := R) (M := CB)⟩
private abbrev CF := ModuleCat.FiniteLength.{0, 0} R
private abbrev a : CF := ⟨CA, finiteA⟩
private abbrev b : CF := ⟨CB, finiteB⟩
private abbrev F : CF ⥤ C := (ModuleCat.finiteLengthProperty R).ι
private abbrev Z : C := F.obj (a ⊞ b)
private abbrev oneA : F.obj a := op (1 : ZMod 6)
private abbrev oneB : F.obj b := op (1 : ZMod 10)
private abbrev twoR : R := op (2 : ℤ)
private abbrev threeR : R := op (3 : ℤ)
private abbrev leftArrow : F.obj a ⟶ Z := F.map (biprod.inl : a ⟶ a ⊞ b)
private abbrev rightArrow : F.obj b ⟶ Z := F.map (biprod.inr : b ⟶ a ⊞ b)
private abbrev fstArrow : Z ⟶ F.obj a := F.map (biprod.fst : a ⊞ b ⟶ a)
private abbrev sndArrow : Z ⟶ F.obj b := F.map (biprod.snd : a ⊞ b ⟶ b)
private abbrev leftPoint : Z := leftArrow.hom oneA
private abbrev rightPoint : Z := rightArrow.hom oneB
private abbrev point : Z := leftPoint + rightPoint

private lemma fst_left : fstArrow.hom leftPoint = oneA := by
  have h : leftArrow ≫ fstArrow = 𝟙 (F.obj a) := by
    change F.map (biprod.inl : a ⟶ a ⊞ b) ≫ F.map biprod.fst = _
    rw [← F.map_comp, biprod.inl_fst, F.map_id]
  exact congrArg (fun f : F.obj a ⟶ F.obj a => f.hom oneA) h
private lemma fst_right : fstArrow.hom rightPoint = 0 := by
  have h : rightArrow ≫ fstArrow = 0 := by
    change F.map (biprod.inr : b ⟶ a ⊞ b) ≫ F.map biprod.fst = _
    rw [← F.map_comp, biprod.inr_fst, F.map_zero]
  exact congrArg (fun f : F.obj b ⟶ F.obj a => f.hom oneB) h
private lemma snd_left : sndArrow.hom leftPoint = 0 := by
  have h : leftArrow ≫ sndArrow = 0 := by
    change F.map (biprod.inl : a ⟶ a ⊞ b) ≫ F.map biprod.snd = _
    rw [← F.map_comp, biprod.inl_snd, F.map_zero]
  exact congrArg (fun f : F.obj a ⟶ F.obj b => f.hom oneA) h
private lemma snd_right : sndArrow.hom rightPoint = oneB := by
  have h : rightArrow ≫ sndArrow = 𝟙 (F.obj b) := by
    change F.map (biprod.inr : b ⟶ a ⊞ b) ≫ F.map biprod.snd = _
    rw [← F.map_comp, biprod.inr_snd, F.map_id]
  exact congrArg (fun f : F.obj b ⟶ F.obj b => f.hom oneB) h
private lemma point_fst : fstArrow.hom point = oneA := by
  rw [fstArrow.hom.map_add, fst_left, fst_right, add_zero]
private lemma point_snd : sndArrow.hom point = oneB := by
  rw [sndArrow.hom.map_add, snd_left, snd_right, zero_add]

private def diagonal : Z ⟶ Z :=
  F.map (biprod.map (twoR • (𝟙 a)) (threeR • (𝟙 b)))
private lemma diagonal_fst : diagonal ≫ fstArrow = fstArrow ≫ (twoR • (𝟙 (F.obj a))) := by
  change F.map (biprod.map (twoR • (𝟙 a)) (threeR • (𝟙 b))) ≫ F.map biprod.fst = _
  rw [← F.map_comp, biprod.map_fst, F.map_comp, F.map_smul, F.map_id]
private lemma diagonal_snd : diagonal ≫ sndArrow = sndArrow ≫ (threeR • (𝟙 (F.obj b))) := by
  change F.map (biprod.map (twoR • (𝟙 a)) (threeR • (𝟙 b))) ≫ F.map biprod.snd = _
  rw [← F.map_comp, biprod.map_snd, F.map_comp, F.map_smul, F.map_id]
private lemma diagonal_point_fst : fstArrow.hom (diagonal.hom point) = op (2 : ZMod 6) := by
  have h := congrArg (fun f : Z ⟶ F.obj a => f.hom point) diagonal_fst
  have hv : (twoR • (𝟙 (F.obj a))).hom (fstArrow.hom point) = op (2 : ZMod 6) := by
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply, point_fst]
    decide
  exact h.trans hv
private lemma diagonal_point_snd : sndArrow.hom (diagonal.hom point) = op (3 : ZMod 10) := by
  have h := congrArg (fun f : Z ⟶ F.obj b => f.hom point) diagonal_snd
  have hv : (threeR • (𝟙 (F.obj b))).hom (sndArrow.hom point) = op (3 : ZMod 10) := by
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, LinearMap.id_apply, point_snd]
    decide
  exact h.trans hv

private def comparison : Z ≅ F.obj a ⊞ F.obj b := F.mapBiprod a b
private lemma comparison_fst : comparison.hom ≫ biprod.fst = fstArrow := by
  rw [comparison, Functor.mapBiprod_hom, biprod.lift_fst]
private lemma comparison_snd : comparison.hom ≫ biprod.snd = sndArrow := by
  rw [comparison, Functor.mapBiprod_hom, biprod.lift_snd]
private lemma comparison_point_fst :
    (biprod.fst : F.obj a ⊞ F.obj b ⟶ F.obj a).hom (comparison.hom.hom point) = oneA :=
  (congrArg (fun f : Z ⟶ F.obj a => f.hom point) comparison_fst).trans point_fst
private lemma comparison_point_snd :
    (biprod.snd : F.obj a ⊞ F.obj b ⟶ F.obj b).hom (comparison.hom.hom point) = oneB :=
  (congrArg (fun f : Z ⟶ F.obj b => f.hom point) comparison_snd).trans point_snd
private abbrev nativeLeft : F.obj a ⊞ F.obj b :=
  (biprod.inl : F.obj a ⟶ F.obj a ⊞ F.obj b).hom oneA
private lemma inverse_left : comparison.inv.hom nativeLeft = leftPoint := by
  have h : (biprod.inl : F.obj a ⟶ F.obj a ⊞ F.obj b) ≫ comparison.inv = leftArrow := by
    rw [comparison, Functor.mapBiprod_inv, biprod.inl_desc]
  exact congrArg (fun f : F.obj a ⟶ Z => f.hom oneA) h

private def sequence : ShortComplex CF :=
  ShortComplex.mk (biprod.inl : a ⟶ a ⊞ b) (biprod.snd : a ⊞ b ⟶ b) biprod.inl_snd
private def splitting : sequence.Splitting :=
  { r := biprod.fst
    s := biprod.inr
    f_r := biprod.inl_fst
    s_g := biprod.inr_snd
    id := by apply biprod.hom_ext <;> simp }
private abbrev mappedSequence := sequence.map F
private abbrev mappedSplitting := splitting.map F

example : ¬ Module.Flat R CA := by
  intro h
  let : Module.Flat R CA := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneA = 0 := by decide
  have he : (op (6 : ℤ) : R) • oneA = (op (6 : ℤ) : R) • (0 : CA) :=
    hz.trans ((smul_zero (op (6 : ℤ)) : (op (6 : ℤ) : R) • (0 : CA) = 0).symm)
  exact (by decide : oneA ≠ 0) (Module.Flat.isSMulRegular_of_isRegular (M := CA) hr he)
example : ¬ Module.Flat R CB := by
  intro h
  let : Module.Flat R CB := h
  have hr : IsRegular (op (10 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (10 : ℤ) : R) • oneB = 0 := by decide
  have he : (op (10 : ℤ) : R) • oneB = (op (10 : ℤ) : R) • (0 : CB) :=
    hz.trans ((smul_zero (op (10 : ℤ)) : (op (10 : ℤ) : R) • (0 : CB) = 0).symm)
  exact (by decide : oneB ≠ 0) (Module.Flat.isSMulRegular_of_isRegular (M := CB) hr he)
example : HasFiniteProducts CF := infer_instance
example : HasFiniteCoproducts CF := infer_instance
example : HasFiniteBiproducts CF := infer_instance
example : PreservesFiniteProducts F := infer_instance
example : PreservesFiniteCoproducts F := infer_instance
example : PreservesBinaryBiproducts F := infer_instance
example : fstArrow.hom point = oneA := point_fst
example : sndArrow.hom point = oneB := point_snd
example : fstArrow.hom (diagonal.hom point) = op (2 : ZMod 6) := diagonal_point_fst
example : sndArrow.hom (diagonal.hom point) = op (3 : ZMod 10) := diagonal_point_snd
example : diagonal ≠ 0 := by
  intro h
  have hz := congrArg (fun f : Z ⟶ Z => fstArrow.hom (f.hom point)) h
  exact (by decide : (op (2 : ZMod 6) : F.obj a) ≠ 0)
    (diagonal_point_fst.symm.trans (hz.trans fstArrow.hom.map_zero))
example : (biprod.fst : F.obj a ⊞ F.obj b ⟶ F.obj a).hom
    (comparison.hom.hom point) = oneA := comparison_point_fst
example : (biprod.snd : F.obj a ⊞ F.obj b ⟶ F.obj b).hom
    (comparison.hom.hom point) = oneB := comparison_point_snd
example : comparison.inv.hom nativeLeft = leftPoint := inverse_left
example : mappedSequence.ShortExact := mappedSplitting.shortExact
example : mappedSplitting.r.hom point = oneA := point_fst
example : mappedSequence.g.hom point = oneB := point_snd
example : leftPoint ≠ 0 := by
  intro h
  exact (by decide : oneA ≠ 0)
    (fst_left.symm.trans ((congrArg fstArrow.hom h).trans fstArrow.hom.map_zero))

end FiniteLengthBiproductTorsionTests
