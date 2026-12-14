/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexKernelNaturality
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
meta import Mathlib.Tactic.NormNum

/-!
# Polynomial coefficients in an actual nonflat augmentation kernel

Evaluation at the square-zero element `(0,1)` is an augmentation-compatible
algebra map from `ℤ[X]` to `ℤ ⋉ ZMod 4`. Its target has nonzero four-torsion
as a module over ℤ. The original polynomial `X²` is nonzero and lies in the
source augmentation kernel, but its image is zero.

The native single-complex functor supplies the actual chain maps. The existing
homogeneous kernel lift is formed before either reader; its naturality sends
the original classes to the evaluated coefficients. The polynomial `X+X²`
reads one in each of its first two positive coefficients, while its mapped
kernel class reads one, and its double reads two, in the square-zero ideal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex.Cochain
open scoped ZeroObject

namespace MathlibExtTest.PolynomialSquareZeroKernelCoefficients

abbrev S := TrivSqZeroExt ℤ (ZMod 4)
abbrev M := ModuleCat.{0} ℤ
abbrev Z : M := ModuleCat.of ℤ ℤ
abbrev P : M := ModuleCat.of ℤ (Polynomial ℤ)
abbrev T : M := ModuleCat.of ℤ S

def nilpotent : S := TrivSqZeroExt.inr (1 : ZMod 4)
def coefficient : Polynomial ℤ →ₐ[ℤ] S := Polynomial.aeval nilpotent
def polynomialAugmentation : Polynomial ℤ →ₐ[ℤ] ℤ := Polynomial.aeval 0
def targetAugmentation : S →ₐ[ℤ] ℤ := TrivSqZeroExt.fstHom ℤ ℤ (ZMod 4)

theorem nilpotent_ne_zero : nilpotent ≠ 0 := by
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  norm_num [nilpotent, TrivSqZeroExt.inr] at hs

theorem nilpotent_square : nilpotent ^ 2 = 0 := by
  simp [nilpotent, pow_two]

theorem coefficient_X : coefficient Polynomial.X = nilpotent := by
  simp [coefficient]

theorem coefficient_X_square : coefficient (Polynomial.X ^ 2) = 0 := by
  simp [coefficient, nilpotent_square]

theorem coefficient_X_add_square :
    coefficient (Polynomial.X + Polynomial.X ^ 2) = nilpotent := by
  simp [coefficient, nilpotent_square]

theorem augmentation_compatibility :
    targetAugmentation.comp coefficient = polynomialAugmentation := by
  apply Polynomial.algHom_ext
  simp [targetAugmentation, coefficient, polynomialAugmentation, nilpotent]

theorem four_kills_nilpotent : (4 : ℤ) • nilpotent = 0 := by
  ext <;> norm_num [nilpotent, TrivSqZeroExt.inr]

theorem target_not_flat : ¬ Module.Flat ℤ S := by
  intro h
  letI : Module.Flat ℤ S := h
  have hr : IsRegular (4 : ℤ) :=
    ⟨fun _ _ hxy => mul_left_cancel₀ (by norm_num) hxy,
      fun _ _ hxy => mul_right_cancel₀ (by norm_num) hxy⟩
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := S) hr
  exact nilpotent_ne_zero (hs (by rw [four_kills_nilpotent, smul_zero]))

abbrev single := HomologicalComplex.single M (ComplexShape.up ℤ) 0
abbrev U := single.obj Z
abbrev A := single.obj P
abbrev B := single.obj T

def point (V : M) (x : V) : Z ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ V x)

theorem point_comp {V W : M} (f : V ⟶ W) (x : V) :
    point V x ≫ f = point W (f.hom x) := by
  ext n
  change f.hom (n • x) = n • f.hom x
  exact f.hom.map_smul n x

theorem point_zero (V : M) : point V (0 : V) = 0 := by
  ext n
  exact smul_zero n

def εP : A ⟶ U := single.map (ModuleCat.ofHom polynomialAugmentation.toLinearMap)
def εS : B ⟶ U := single.map (ModuleCat.ofHom targetAugmentation.toLinearMap)
def α : A ⟶ B := single.map (ModuleCat.ofHom coefficient.toLinearMap)

def polynomialPoint (p : Polynomial ℤ) : U ⟶ A := single.map (point P p)
def targetPoint (b : S) : U ⟶ B := single.map (point T b)

theorem polynomialPoint_comp_coefficient (p : Polynomial ℤ) :
    polynomialPoint p ≫ α = targetPoint (coefficient p) := by
  rw [polynomialPoint, α, targetPoint, ← single.map_comp, point_comp]

theorem polynomialPoint_comp_augmentation (p : Polynomial ℤ) :
    polynomialPoint p ≫ εP = single.map (point Z (polynomialAugmentation p)) := by
  rw [polynomialPoint, εP, ← single.map_comp, point_comp]

theorem polynomialPoint_annihilated (p : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) : polynomialPoint p ≫ εP = 0 := by
  rw [polynomialPoint_comp_augmentation, hp, point_zero, Functor.map_zero]

theorem targetPoint_annihilated (b : S)
    (hb : targetAugmentation b = 0) : targetPoint b ≫ εS = 0 := by
  rw [targetPoint, εS, ← single.map_comp, point_comp]
  change single.map (point Z (targetAugmentation b)) = 0
  rw [hb, point_zero, Functor.map_zero]

theorem chain_augmentation_square : εP ≫ 𝟙 U = α ≫ εS := by
  have h : ModuleCat.ofHom polynomialAugmentation.toLinearMap =
      ModuleCat.ofHom coefficient.toLinearMap ≫
        ModuleCat.ofHom targetAugmentation.toLinearMap := by
    ext p
    change polynomialAugmentation p = targetAugmentation (coefficient p)
    exact (congrArg (fun f : Polynomial ℤ →ₐ[ℤ] ℤ => f p)
      augmentation_compatibility).symm
  simpa only [εP, εS, α, Category.comp_id, ← single.map_comp] using
    congrArg (fun f : P ⟶ Z => single.map f) h

def κ : kernel εP ⟶ kernel εS :=
  kernel.map εP εS α (𝟙 U) chain_augmentation_square

def originalClass (p : Polynomial ℤ) (hp : polynomialAugmentation p = 0) :
    HomComplex.Cochain U (kernel εP) 0 :=
  liftKernel εP (ofHom (polynomialPoint p)) (by
    rw [← ofHom_comp, polynomialPoint_annihilated p hp, ofHom_zero])

def evaluatedClass (b : S) (hb : targetAugmentation b = 0) :
    HomComplex.Cochain U (kernel εS) 0 :=
  liftKernel εS (ofHom (targetPoint b)) (by
    rw [← ofHom_comp, targetPoint_annihilated b hb, ofHom_zero])

def ambientReader {V : M} (z : HomComplex.Cochain U (single.obj V) 0) : V :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 V).hom.hom
    ((z.v 0 0 rfl).hom ((singleObjXSelf (ComplexShape.up ℤ) 0 Z).inv.hom 1))

theorem ambientReader_point {V : M} (x : V) :
    ambientReader (ofHom (single.map (point V x))) = x := by
  let eZ := singleObjXSelf (ComplexShape.up ℤ) 0 Z
  let eV := singleObjXSelf (ComplexShape.up ℤ) 0 V
  have hz : eZ.hom.hom (eZ.inv.hom (1 : ℤ)) = 1 := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom eZ.inv_hom_id (1 : ℤ)
  have hv : eV.hom.hom (eV.inv.hom x) = x := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom eV.inv_hom_id x
  unfold ambientReader
  rw [ofHom_v, single_map_f_self]
  change eV.hom.hom (eV.inv.hom ((point V x).hom
    (eZ.hom.hom (eZ.inv.hom (1 : ℤ))))) = x
  rw [hz]
  change eV.hom.hom (eV.inv.hom ((1 : ℤ) • x)) = x
  rw [one_smul]
  exact hv

def polynomialReader (z : HomComplex.Cochain U (kernel εP) 0) : Polynomial ℤ :=
  ambientReader (z.comp (ofHom (kernel.ι εP)) (add_zero 0))

def coefficientReader (z : HomComplex.Cochain U (kernel εS) 0) : S :=
  ambientReader (z.comp (ofHom (kernel.ι εS)) (add_zero 0))

theorem polynomialReader_zero : polynomialReader 0 = 0 := by
  simp [polynomialReader, ambientReader]

theorem coefficientReader_zero : coefficientReader 0 = 0 := by
  simp [coefficientReader, ambientReader]

theorem originalClass_read (p : Polynomial ℤ) (hp : polynomialAugmentation p = 0) :
    polynomialReader (originalClass p hp) = p := by
  rw [polynomialReader, originalClass, liftKernel_comp_ι]
  exact ambientReader_point p

theorem evaluatedClass_read (b : S) (hb : targetAugmentation b = 0) :
    coefficientReader (evaluatedClass b hb) = b := by
  rw [coefficientReader, evaluatedClass, liftKernel_comp_ι]
  exact ambientReader_point b

theorem originalClass_coefficient_naturality (p : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) :
    (originalClass p hp).comp (ofHom κ) (add_zero 0) =
      evaluatedClass (coefficient p) (by
        have h := congrArg (fun f : Polynomial ℤ →ₐ[ℤ] ℤ => f p)
          augmentation_compatibility
        exact h.trans hp) := by
  have h := liftKernel_naturality εP εS α (𝟙 U) chain_augmentation_square
    (ofHom (polynomialPoint p)) (by
      rw [← ofHom_comp, polynomialPoint_annihilated p hp, ofHom_zero])
  simpa only [originalClass, evaluatedClass, κ, ← ofHom_comp,
    polynomialPoint_comp_coefficient] using h

theorem mapped_originalClass_read (p : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) :
    coefficientReader ((originalClass p hp).comp (ofHom κ) (add_zero 0)) =
      coefficient p := by
  rw [originalClass_coefficient_naturality, evaluatedClass_read]

theorem κ_not_mono : ¬ Mono κ := by
  intro hκ
  letI : Mono κ := hκ
  let l : U ⟶ kernel εP := kernel.lift εP
    (polynomialPoint (Polynomial.X ^ 2)) (polynomialPoint_annihilated _ (by
      simp [polynomialAugmentation]))
  have hz : l ≫ κ = 0 := by
    apply (cancel_mono (kernel.ι εS)).1
    simp only [Category.assoc, κ, kernel.lift_ι, Category.comp_id]
    rw [← Category.assoc,
      show l ≫ kernel.ι εP = polynomialPoint (Polynomial.X ^ 2) from
      kernel.lift_ι _ _ _, polynomialPoint_comp_coefficient, coefficient_X_square]
    simp only [targetPoint, point_zero, Functor.map_zero, zero_comp]
  have hl : l = 0 := (cancel_mono κ).1 (by rw [hz, zero_comp])
  have hp : polynomialPoint (Polynomial.X ^ 2) = 0 := by
    simpa only [l, kernel.lift_ι, zero_comp] using
      congrArg (fun f : U ⟶ kernel εP => f ≫ kernel.ι εP) hl
  have hm : point P (Polynomial.X ^ 2) = 0 := single.map_injective (by
    simpa only [polynomialPoint, Functor.map_zero] using hp)
  have hX : (Polynomial.X ^ 2 : Polynomial ℤ) = 0 := by
    simpa [point] using ConcreteCategory.congr_hom hm (1 : ℤ)
  exact (pow_ne_zero 2 Polynomial.X_ne_zero) hX

theorem original_square_ne_zero :
    originalClass (Polynomial.X ^ 2) (by simp [polynomialAugmentation]) ≠ 0 := by
  intro h
  have hc := congrArg (fun z => (polynomialReader z).coeff 2) h
  rw [originalClass_read, polynomialReader_zero] at hc
  norm_num at hc

theorem mapped_square_zero :
    (originalClass (Polynomial.X ^ 2) (by simp [polynomialAugmentation])).comp
      (ofHom κ) (add_zero 0) = 0 := by
  apply comp_ofHom_kernel_injective εS
  simp only [κ]
  rw [comp_kernel_map_ι, originalClass, liftKernel_comp_ι, ← ofHom_comp,
    polynomialPoint_comp_coefficient, coefficient_X_square]
  simp only [targetPoint, point_zero, Functor.map_zero, ofHom_zero,
    HomComplex.Cochain.zero_comp]

theorem mapped_X_add_square_ne_zero :
    (originalClass (Polynomial.X + Polynomial.X ^ 2)
      (by simp [polynomialAugmentation])).comp (ofHom κ) (add_zero 0) ≠ 0 := by
  intro h
  have hc := congrArg (fun z => (coefficientReader z).snd) h
  rw [mapped_originalClass_read, coefficient_X_add_square, coefficientReader_zero] at hc
  norm_num [nilpotent, TrivSqZeroExt.inr] at hc

example : (polynomialReader (originalClass (Polynomial.X + Polynomial.X ^ 2)
    (by simp [polynomialAugmentation]))).coeff 1 = 1 := by
  simpa using congrArg (fun p : Polynomial ℤ => p.coeff 1)
    (originalClass_read (Polynomial.X + Polynomial.X ^ 2)
      (by simp [polynomialAugmentation]))

example : (polynomialReader (originalClass (Polynomial.X + Polynomial.X ^ 2)
    (by simp [polynomialAugmentation]))).coeff 2 = 1 := by
  simpa using congrArg (fun p : Polynomial ℤ => p.coeff 2)
    (originalClass_read (Polynomial.X + Polynomial.X ^ 2)
      (by simp [polynomialAugmentation]))

example : (coefficientReader ((originalClass (Polynomial.X + Polynomial.X ^ 2)
    (by simp [polynomialAugmentation])).comp (ofHom κ) (add_zero 0))).snd = 1 := by
  simpa [coefficient_X_add_square, nilpotent, TrivSqZeroExt.inr] using
    congrArg TrivSqZeroExt.snd (mapped_originalClass_read
      (Polynomial.X + Polynomial.X ^ 2) (by simp [polynomialAugmentation]))

example : (coefficientReader ((originalClass (2 * Polynomial.X)
    (by simp [polynomialAugmentation])).comp (ofHom κ) (add_zero 0))).snd = 2 := by
  simpa [coefficient, nilpotent, TrivSqZeroExt.inr] using
    congrArg TrivSqZeroExt.snd (mapped_originalClass_read
      (2 * Polynomial.X) (by simp [polynomialAugmentation]))

example : coefficientReader ((originalClass (Polynomial.X ^ 2)
    (by simp [polynomialAugmentation])).comp (ofHom κ) (add_zero 0)) = 0 := by
  rw [mapped_originalClass_read, coefficient_X_square]

example : (2 : ZMod 4) * 2 = 0 := by norm_num

example : (coefficientReader ((originalClass (2 * Polynomial.X)
    (by simp [polynomialAugmentation])).comp (ofHom κ) (add_zero 0))).snd * 2 = 0 := by
  have h : (coefficientReader ((originalClass (2 * Polynomial.X)
      (by simp [polynomialAugmentation])).comp (ofHom κ) (add_zero 0))).snd =
      (2 : ZMod 4) := by
    simpa [coefficient, nilpotent, TrivSqZeroExt.inr] using
      congrArg TrivSqZeroExt.snd (mapped_originalClass_read
        (2 * Polynomial.X) (by simp [polynomialAugmentation]))
  simpa only [h] using (show (2 : ZMod 4) * 2 = 0 by norm_num)

end MathlibExtTest.PolynomialSquareZeroKernelCoefficients
