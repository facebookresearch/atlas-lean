/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTensorProduct
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Consumers of the tensor spectrum comparison

The tests use independent algebra universes for stage and external naturality, the literal
cartesian projections, and two unequal points in a characteristic-two ring whose two
nilpotent generator values have nonzero mixed product.
-/

@[expose] public section

noncomputable section

namespace WeilSpectrumTensorProductTest

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite WeilSpectrum
open scoped AddMonObj MonObj RingObj CommRingObj TensorProduct

universe u v uₖ w w' a a'

section Abstract

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))
  {W : Type w} [CommRing W] [Algebra k W] {V : Type w'} [CommRing V] [Algebra k V]
  {A : Type a} [CommRing A] [Algebra k A] {B : Type a'} [CommRing B] [Algebra k B]
  {S T X Y Z : C}

example (q : S ⟶ T) (p : PointHom scalars (W ⊗[k] V) T) :
    (tensorPresheafIso scalars W V).hom.app (op S) ((presheaf scalars (W ⊗[k] V)).map q.op p) =
      (pointPairPresheaf scalars W V).map q.op ((tensorPresheafIso scalars W V).hom.app (op T) p) :=
  tensorPointEquiv_restrict scalars W V q p

example (p : PointHom scalars W T × PointHom scalars V T) :
    (tensorPresheafIso scalars W V).hom.app (op T)
      ((tensorPresheafIso scalars W V).inv.app (op T) p) = p :=
  (tensorPointEquiv scalars W V T).apply_symm_apply p

example (f : A →ₐ[k] W) (g : B →ₐ[k] V) (p : PointHom scalars (W ⊗[k] V) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    tensorPointEquiv scalars A B T (p.comp (Algebra.TensorProduct.map f g)) =
      ((tensorPointEquiv scalars W V T p).1.comp f, (tensorPointEquiv scalars W V T p).2.comp g) :=
  tensorPointEquiv_comp_tensorMap scalars W V f g p

variable (eW : (presheaf scalars W).RepresentableBy X) (eV : (presheaf scalars V).RepresentableBy Y)
  (e : (presheaf scalars (W ⊗[k] V)).RepresentableBy Z)

example : (tensorIsoProduct eW eV e).hom ≫ fst X Y = map e eW Algebra.TensorProduct.includeLeft ∧
    (tensorIsoProduct eW eV e).hom ≫ snd X Y = map e eV Algebra.TensorProduct.includeRight :=
  ⟨tensorIsoProduct_hom_fst eW eV e, tensorIsoProduct_hom_snd eW eV e⟩

example : (tensorIsoProduct eW eV e).hom ≫ (tensorIsoProduct eW eV e).inv = 𝟙 Z ∧
    (tensorIsoProduct eW eV e).inv ≫ (tensorIsoProduct eW eV e).hom = 𝟙 (X ⊗ Y) :=
  ⟨(tensorIsoProduct eW eV e).hom_inv_id, (tensorIsoProduct eW eV e).inv_hom_id⟩

example (p : PointHom scalars (W ⊗[k] V) T) :
    (tensorRepresentableBy eW eV).homEquiv.symm p ≫ snd X Y =
      eV.homEquiv.symm (tensorPointEquiv scalars W V T p).2 := by
  rw [tensorRepresentableBy_symm_apply, lift_snd]

end Abstract

section CharacteristicTwo

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev k₂ := ZMod 2
private abbrev E := DualNumber k₂
private abbrev D₂ := DualNumber E

/-- The inner infinitesimal in the constant coefficient of the outer dual number. -/
private abbrev inner : D₂ := TrivSqZeroExt.inl (DualNumber.eps : E)

/-- The outer infinitesimal. -/
private abbrev outer : D₂ := DualNumber.eps

private theorem inner_sq : inner * inner = 0 := by
  change (TrivSqZeroExt.inlAlgHom k₂ E E) DualNumber.eps *
    (TrivSqZeroExt.inlAlgHom k₂ E E) DualNumber.eps = 0
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

private theorem mixed_ne_zero : inner * outer ≠ 0 := by
  intro h
  have h' := congrArg (fun z : D₂ ↦ z.snd.snd) h
  exact (one_ne_zero : (1 : k₂) ≠ 0) h'

/-- The global scalar map sends a scalar to its constant function. -/
private def scalars₂ : k₂ →+* (𝟙_ (Type 0) ⟶ D₂) where
  toFun a := ↾fun _ ↦ algebraMap k₂ D₂ a
  map_one' := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_one (algebraMap k₂ D₂))
  map_zero' := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_zero (algebraMap k₂ D₂))
  map_add' a b := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_add (algebraMap k₂ D₂) a b)
  map_mul' a b := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_mul (algebraMap k₂ D₂) a b)

private def firstValue : Bool ⟶ D₂ := ↾fun b ↦ if b then inner else 0
private def secondValue : Bool ⟶ D₂ := ↾fun _ ↦ outer

private theorem firstValue_sq : firstValue * firstValue = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change firstValue b * firstValue b = 0
  cases b <;> simp [firstValue, inner_sq]

private theorem secondValue_sq : secondValue * secondValue = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  exact DualNumber.eps_mul_eps

/-- Make a unital dual-number point independently of the tensor comparison. -/
private def dualPoint (x : Bool ⟶ D₂) (hx : x * x = 0) : PointHom scalars₂ E Bool :=
  letI := PolynomialLocus.scalarAlgebra D₂ scalars₂ Bool
  DualNumber.lift (R := k₂) (A := k₂) (B := Bool ⟶ D₂)
    ⟨(Algebra.ofId k₂ (Bool ⟶ D₂), x), hx, fun a ↦ (Algebra.commutes a x).symm⟩

private theorem dualPoint_eps (x : Bool ⟶ D₂) (hx : x * x = 0) :
    dualPoint x hx DualNumber.eps = x := by
  let := PolynomialLocus.scalarAlgebra D₂ scalars₂ Bool
  exact DualNumber.lift_apply_eps (R := k₂) (A := k₂) (B := Bool ⟶ D₂) _

private abbrev firstPoint := dualPoint firstValue firstValue_sq
private abbrev secondPoint := dualPoint secondValue secondValue_sq
private abbrev orderedPair := (firstPoint, secondPoint)

example : firstPoint ≠ secondPoint := by
  intro h
  have h' := congrArg (fun p : PointHom scalars₂ E Bool ↦ p DualNumber.eps false) h
  rw [dualPoint_eps, dualPoint_eps] at h'
  change (0 : D₂) = outer at h'
  exact (zero_ne_one : (0 : k₂) ≠ 1) (congrArg (fun z : D₂ ↦ z.snd.fst) h')

/-- Assemble the ordered pair and compute a genuinely mixed pure tensor. -/
example : ((tensorPointEquiv scalars₂ E E Bool).symm orderedPair)
    (DualNumber.eps ⊗ₜ[k₂] DualNumber.eps) true ≠ 0 := by
  rw [tensorPointEquiv_symm_tmul, dualPoint_eps, dualPoint_eps]
  exact mixed_ne_zero

private def nativeTensorPoint : PointHom scalars₂ (E ⊗[k₂] E) Bool :=
  letI := PolynomialLocus.scalarAlgebra D₂ scalars₂ Bool
  Algebra.TensorProduct.lift (R := k₂) (S := k₂) (A := E) (B := E) (C := Bool ⟶ D₂)
    firstPoint secondPoint (fun a b ↦ Commute.all (firstPoint a) (secondPoint b))

/-- Read both individual maps from an independently supplied tensor lift. -/
private theorem nativeTensor_readback :
    tensorPointEquiv scalars₂ E E Bool nativeTensorPoint = orderedPair := by
  let := PolynomialLocus.scalarAlgebra D₂ scalars₂ Bool
  apply Prod.ext
  · rw [tensorPointEquiv_fst]
    exact Algebra.TensorProduct.lift_comp_includeLeft (R := k₂) (S := k₂)
      firstPoint secondPoint (fun a b ↦ Commute.all (firstPoint a) (secondPoint b))
  · rw [tensorPointEquiv_snd]
    exact Algebra.TensorProduct.lift_comp_includeRight' (R := k₂)
      firstPoint secondPoint (fun a b ↦ Commute.all (firstPoint a) (secondPoint b))

example : (tensorPointEquiv scalars₂ E E Bool).symm orderedPair = nativeTensorPoint :=
  (congrArg (tensorPointEquiv scalars₂ E E Bool).symm nativeTensor_readback).symm.trans
    ((tensorPointEquiv scalars₂ E E Bool).symm_apply_apply nativeTensorPoint)

example : tensorPointEquiv scalars₂ E E Bool
    ((tensorPointEquiv scalars₂ E E Bool).symm orderedPair) = orderedPair :=
  (tensorPointEquiv scalars₂ E E Bool).apply_symm_apply orderedPair

private abbrev diskRep := dualNumberRepresentableBy scalars₂
private abbrev productRep := tensorRepresentableBy diskRep diskRep

/-- Inverting the product representation of the supplied tensor map gives the two prescribed
coordinates, in their original order. -/
example :
    (productRep.homEquiv.symm nativeTensorPoint ≫ fst _ _) ≫ firstOrderInfinitesimals.ι D₂ =
        firstValue ∧
      (productRep.homEquiv.symm nativeTensorPoint ≫ snd _ _) ≫ firstOrderInfinitesimals.ι D₂ =
        secondValue := by
  rw [tensorRepresentableBy_symm_apply, nativeTensor_readback, lift_fst, lift_snd,
    dualNumber_homEquiv_symm_ι, dualNumber_homEquiv_symm_ι, dualPoint_eps, dualPoint_eps]
  exact ⟨rfl, rfl⟩

/-- Classifying the cartesian pairing gives back the original unital tensor map. -/
example : productRep.homEquiv
    (lift (diskRep.homEquiv.symm firstPoint) (diskRep.homEquiv.symm secondPoint)) =
      nativeTensorPoint := by
  have h := productRep.homEquiv.apply_symm_apply nativeTensorPoint
  rw [tensorRepresentableBy_symm_apply, nativeTensor_readback] at h
  exact h

end CharacteristicTwo

end WeilSpectrumTensorProductTest
