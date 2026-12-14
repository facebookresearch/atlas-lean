/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonClasses
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonCoefficientLinear
public import MathlibExtTest.Algebra.Category.ModuleCat.PolynomialSquareZeroTorKernelTests
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-!
# A nonzero original polynomial kernel obstruction and native Tor class

The original coefficient ring contains the explicit nonzero element
`nilpotent`, killed by integer four. The integer quotient sequence gives
an original tensor-kernel class with that reader before any derived Iso.
Its canonical first Tor lift maps through the actual split inclusion of
`ZMod 4` into the coefficient module. The published polynomial presentation
then reads the same nonzero Tor class in its actual comparison kernel.

The argument uses the explicit torsion element and native boundary maps.
Nonflatness is retained as a separate property of the original coefficients.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta
open MathlibExtTest.PolynomialSquareZeroKernelCoefficients
open MathlibExtTest.PolynomialSquareZeroTorKernel

namespace MathlibExtTest.PolynomialSquareZeroNonzeroTor

abbrev Q₄ : M := ModuleCat.of ℤ (ZMod 4)
abbrev F : M ⥤ M := (tensoringLeft M).obj T
abbrev T₁ : M ⥤ M := (Tor M 1).obj T

def fourMap : Z ⟶ Z := point Z 4
def quotientMap : Z ⟶ Q₄ := point Q₄ 1
def nilpotentPoint : Z ⟶ T := point T nilpotent

theorem quotientMap_apply (n : ℤ) : quotientMap n = (n : ZMod 4) := by
  simp [quotientMap, point, zsmul_eq_mul]

instance quotientMap_epi : Epi quotientMap := by
  apply (ModuleCat.epi_iff_surjective quotientMap).2
  intro x
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective x
  exact ⟨n, (quotientMap_apply n).trans hn⟩

instance fourMap_mono : Mono fourMap := by
  apply (ModuleCat.mono_iff_injective fourMap).2
  intro n m h
  have hm : n * (4 : ℤ) = m * (4 : ℤ) := by
    simpa [fourMap, point, Int.smul_eq_mul] using h
  exact mul_right_cancel₀ (by norm_num) hm

theorem fourMap_quotientMap : fourMap ≫ quotientMap = 0 := by
  ext n
  rw [ModuleCat.comp_apply, quotientMap_apply]
  simpa [fourMap, point, Int.smul_eq_mul] using
    (show (n : ZMod 4) * (4 : ZMod 4) = 0 by norm_num)

def quotientSequence : ShortComplex M :=
  ShortComplex.mk fourMap quotientMap fourMap_quotientMap

theorem quotientSequence_exact : quotientSequence.Exact := by
  apply (quotientSequence.moduleCat_exact_iff).2
  intro n hn
  have hzero : (n : ZMod 4) = 0 := by
    simpa only [quotientSequence, quotientMap_apply] using hn
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 4).1 hzero
  refine ⟨m, ?_⟩
  simpa [quotientSequence, fourMap, point, Int.smul_eq_mul, mul_comm] using hm.symm

theorem quotientSequence_shortExact : quotientSequence.ShortExact :=
  ShortComplex.ShortExact.mk' quotientSequence_exact (by infer_instance) (by infer_instance)

def quotientKernelChart : kernel quotientMap ≅ Z :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel quotientMap) quotientSequence_exact.fIsKernel

@[reassoc (attr := simp)]
theorem quotientKernelChart_inv_ι :
    quotientKernelChart.inv ≫ kernel.ι quotientMap = fourMap :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem quotientKernelChart_hom_four :
    quotientKernelChart.hom ≫ fourMap = kernel.ι quotientMap :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

def extendedKernelChart : F.obj (kernel quotientMap) ≅ T :=
  F.mapIso quotientKernelChart ≪≫ ρ_ T

def originalKernelClass : Z ⟶ F.obj (kernel quotientMap) :=
  nilpotentPoint ≫ extendedKernelChart.inv

@[reassoc (attr := simp)]
theorem originalKernelClass_read : originalKernelClass ≫ extendedKernelChart.hom =
    nilpotentPoint := by
  simp only [originalKernelClass, Category.assoc, Iso.inv_hom_id, comp_id]

theorem nilpotentPoint_ne_zero : nilpotentPoint ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  apply nilpotent_ne_zero
  simpa [nilpotentPoint, point] using hv

theorem originalKernelClass_ne_zero : originalKernelClass ≠ 0 := by
  intro h
  exact nilpotentPoint_ne_zero (by rw [← originalKernelClass_read, h, zero_comp])

theorem nilpotentPoint_tensor_four_zero : nilpotentPoint ≫ (ρ_ T).inv ≫ F.map fourMap = 0 := by
  ext n
  change (F.map fourMap) (((ρ_ T).inv) (n • nilpotent)) = 0
  rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
  change (T ◁ fourMap) ((n • nilpotent) ⊗ₜ[ℤ] 1) = 0
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  change (n • nilpotent) ⊗ₜ[ℤ] ((4 : ℤ) • (1 : ℤ)) = 0
  rw [← TensorProduct.smul_tmul]
  have hz : (4 : ℤ) • (n • nilpotent) = 0 := by
    rw [smul_comm, four_kills_nilpotent, smul_zero]
  rw [hz, TensorProduct.zero_tmul]

theorem originalKernelClass_ambient_zero : originalKernelClass ≫ F.map (kernel.ι quotientMap) =
    0 := by
  calc
    _ = nilpotentPoint ≫ (ρ_ T).inv ≫
        F.map (quotientKernelChart.inv ≫ kernel.ι quotientMap) := by
      simp only [originalKernelClass, extendedKernelChart, Iso.trans_inv,
        Functor.mapIso_inv, Category.assoc, ← F.map_comp]
    _ = nilpotentPoint ≫ (ρ_ T).inv ≫ F.map fourMap := by
      rw [quotientKernelChart_inv_ι]
    _ = 0 := nilpotentPoint_tensor_four_zero

instance integerProjective : Projective Z := by infer_instance

def quotientTorClass : Z ⟶ T₁.obj Q₄ :=
  firstDerivedKernelClass F quotientMap originalKernelClass
    originalKernelClass_ambient_zero

@[reassoc (attr := simp)]
theorem quotientTorClass_boundary : quotientTorClass ≫ kernelComparisonDelta F quotientMap =
    originalKernelClass :=
  firstDerivedKernelClass_boundary F quotientMap originalKernelClass
    originalKernelClass_ambient_zero

theorem quotientTorClass_ne_zero : quotientTorClass ≠ 0 :=
  firstDerivedKernelClass_ne_zero F quotientMap originalKernelClass
    originalKernelClass_ambient_zero originalKernelClass_ne_zero

theorem quotientSequenceDelta_reader :
    LDdelta F 0 quotientSequence quotientSequence_shortExact ≫
        F.fromLeftDerivedZero.app Z ≫ (ρ_ T).hom =
      kernelComparisonDelta F quotientMap ≫ extendedKernelChart.hom := by
  let hK : (ShortComplex.kernelSequence quotientMap).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact quotientMap)
      (by infer_instance) (by infer_instance)
  let φ : ShortComplex.kernelSequence quotientMap ⟶ quotientSequence :=
    { τ₁ := quotientKernelChart.hom
      τ₂ := 𝟙 Z
      τ₃ := 𝟙 Q₄
      comm₁₂ := by simpa only [comp_id] using quotientKernelChart_hom_four
      comm₂₃ := by simp only [id_comp, comp_id] }
  have hd := LDdelta_natural F 0 quotientSequence
    (ShortComplex.kernelSequence quotientMap) φ quotientSequence_shortExact hK
  have hδ : LDdelta F 0 quotientSequence quotientSequence_shortExact =
      LDdelta F 0 (ShortComplex.kernelSequence quotientMap) hK ≫
        (F.leftDerived 0).map quotientKernelChart.hom := by
    simpa only [φ, Functor.map_id, id_comp] using hd
  calc
    _ = LDdelta F 0 (ShortComplex.kernelSequence quotientMap) hK ≫
        (F.leftDerived 0).map quotientKernelChart.hom ≫
          F.fromLeftDerivedZero.app Z ≫ (ρ_ T).hom := by
      simpa only [Category.assoc] using
        congrArg (fun t => t ≫ F.fromLeftDerivedZero.app Z ≫ (ρ_ T).hom) hδ
    _ = LDdelta F 0 (ShortComplex.kernelSequence quotientMap) hK ≫
        F.fromLeftDerivedZero.app (kernel quotientMap) ≫
          F.map quotientKernelChart.hom ≫ (ρ_ T).hom := by
      simpa only [Category.assoc] using
        congrArg (fun t => LDdelta F 0 (ShortComplex.kernelSequence quotientMap) hK ≫
          t ≫ (ρ_ T).hom) (F.fromLeftDerivedZero.naturality quotientKernelChart.hom)
    _ = _ := by
      simp only [kernelComparisonDelta, extendedKernelChart, Iso.trans_hom,
        Functor.mapIso_hom, Category.assoc]

@[reassoc]
theorem quotientTorClass_fourSequence_read :
    quotientTorClass ≫ LDdelta F 0 quotientSequence quotientSequence_shortExact ≫
        F.fromLeftDerivedZero.app Z ≫ (ρ_ T).hom = nilpotentPoint := by
  calc
    _ = quotientTorClass ≫ kernelComparisonDelta F quotientMap ≫
        extendedKernelChart.hom := by
      simpa only [Category.assoc] using
        congrArg (fun t => quotientTorClass ≫ t) quotientSequenceDelta_reader
    _ = _ := by
      simp only [quotientTorClass_boundary_assoc, originalKernelClass_read]

def torsionInclusion : Q₄ ⟶ T := ModuleCat.ofHom
  { toFun := TrivSqZeroExt.inr
    map_add' := TrivSqZeroExt.inr_add
    map_smul' := TrivSqZeroExt.inr_smul }

def torsionProjection : T ⟶ Q₄ := ModuleCat.ofHom
  { toFun := TrivSqZeroExt.snd
    map_add' := TrivSqZeroExt.snd_add
    map_smul' := TrivSqZeroExt.snd_smul }

@[simp]
theorem torsionInclusion_projection : torsionInclusion ≫ torsionProjection = 𝟙 Q₄ := by
  ext x
  rfl

def originalTorClass : Z ⟶ T₁.obj T := quotientTorClass ≫ T₁.map torsionInclusion

@[reassoc (attr := simp)]
theorem originalTorClass_projection : originalTorClass ≫ T₁.map torsionProjection =
    quotientTorClass := by
  simp only [originalTorClass, Category.assoc, ← T₁.map_comp,
    torsionInclusion_projection, T₁.map_id, comp_id]

theorem originalTorClass_ne_zero : originalTorClass ≠ 0 := by
  intro h
  exact quotientTorClass_ne_zero (by rw [← originalTorClass_projection, h, zero_comp])

def originalTorElement : T₁.obj T := originalTorClass.hom 1

theorem originalTorClass_apply (n : ℤ) : originalTorClass.hom n = n • originalTorElement := by
  simpa only [originalTorElement, Int.smul_eq_mul, mul_one] using
    originalTorClass.hom.map_smul n (1 : ℤ)

theorem originalTorElement_ne_zero : originalTorElement ≠ 0 := by
  intro h
  apply originalTorClass_ne_zero
  ext n
  simp only [originalTorClass_apply, h, smul_zero]

def polynomialObstructionClass : Z ⟶
    kernel (kernelComparison coefficientMap ((tensoringLeft M).obj T)) :=
  originalTorClass ≫ originalTorKernelIso.hom

@[reassoc]
theorem polynomialObstructionClass_ι :
    polynomialObstructionClass ≫
        kernel.ι (kernelComparison coefficientMap ((tensoringLeft M).obj T)) =
      originalTorClass ≫ kernelComparisonDelta F coefficientMap := by
  simp only [polynomialObstructionClass, Category.assoc, originalTorKernelIso_hom_ι]

theorem polynomialObstructionClass_ne_zero : polynomialObstructionClass ≠ 0 := by
  intro h
  have ht := congrArg (fun t => t ≫ originalTorKernelIso.inv) h
  apply originalTorClass_ne_zero
  simpa only [polynomialObstructionClass, Category.assoc, Iso.hom_inv_id, comp_id,
    zero_comp] using ht

def polynomialKernelClass : Z ⟶ F.obj (kernel coefficientMap) :=
  polynomialObstructionClass ≫ kernel.ι (kernelComparison coefficientMap F)

theorem polynomialKernelClass_ne_zero : polynomialKernelClass ≠ 0 := by
  intro h
  apply polynomialObstructionClass_ne_zero
  apply (cancel_mono (kernel.ι (kernelComparison coefficientMap F))).1
  simpa only [polynomialKernelClass, zero_comp] using h

@[reassoc (attr := simp)]
theorem polynomialKernelClass_comparison_zero : polynomialKernelClass ≫
    kernelComparison coefficientMap F = 0 := by
  simp only [polynomialKernelClass, Category.assoc, kernel.condition, comp_zero]

def polynomialKernelElement : F.obj (kernel coefficientMap) := polynomialKernelClass.hom 1

theorem polynomialKernelElement_ne_zero : polynomialKernelElement ≠ 0 := by
  intro h
  apply polynomialKernelClass_ne_zero
  ext n
  have hn : polynomialKernelClass.hom n = n • polynomialKernelElement := by
    simpa only [polynomialKernelElement, Int.smul_eq_mul, mul_one] using
      polynomialKernelClass.hom.map_smul n (1 : ℤ)
  simp only [hn, h, smul_zero]

theorem polynomialKernelElement_comparison_zero :
    kernelComparison coefficientMap F polynomialKernelElement = 0 := by
  simpa only [polynomialKernelElement, ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom polynomialKernelClass_comparison_zero (1 : ℤ)

theorem polynomialComparison_not_mono : ¬ Mono (kernelComparison coefficientMap F) := by
  intro h
  haveI comparisonMono := h
  apply polynomialKernelClass_ne_zero
  apply (cancel_mono (kernelComparison coefficientMap F)).1
  simp only [polynomialKernelClass_comparison_zero, zero_comp]

theorem polynomialComparison_not_isIso : ¬ IsIso (kernelComparison coefficientMap F) := by
  intro h
  haveI comparisonIso := h
  exact polynomialComparison_not_mono (by infer_instance)

theorem polynomialKernel_not_preserved : ¬ PreservesLimit (parallelPair coefficientMap 0) F := by
  intro h
  haveI originalKernelPreserved := h
  exact polynomialComparison_not_mono (by infer_instance)

theorem originalTorObject_not_isZero : ¬ IsZero (T₁.obj T) := by
  intro h
  exact originalTorClass_ne_zero (h.eq_of_tgt _ _)

theorem nilpotentPoint_four : (4 : ℤ) • nilpotentPoint = 0 := by
  ext n
  change (4 : ℤ) • (n • nilpotent) = 0
  rw [smul_comm, four_kills_nilpotent, smul_zero]

theorem nilpotentPoint_two_ne_zero : (2 : ℤ) • nilpotentPoint ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  have hs := congrArg TrivSqZeroExt.snd hv
  norm_num [nilpotentPoint, point, nilpotent, TrivSqZeroExt.inr] at hs

theorem originalKernelClass_four : (4 : ℤ) • originalKernelClass = 0 := by
  apply (cancel_mono extendedKernelChart.hom).1
  simp only [Preadditive.zsmul_comp, originalKernelClass_read, nilpotentPoint_four, zero_comp]

theorem originalKernelClass_two_ne_zero : (2 : ℤ) • originalKernelClass ≠ 0 := by
  intro h
  exact nilpotentPoint_two_ne_zero (by
    simpa only [Preadditive.zsmul_comp, originalKernelClass_read, zero_comp] using
      congrArg (fun t => t ≫ extendedKernelChart.hom) h)

theorem quotientTorClass_four : (4 : ℤ) • quotientTorClass = 0 := by
  haveI boundaryMono : Mono (kernelComparisonDelta F quotientMap) := by
    rw [← kernelComparisonFirstDerivedIso_hom_ι F quotientMap]
    infer_instance
  apply (cancel_mono (kernelComparisonDelta F quotientMap)).1
  simp only [Preadditive.zsmul_comp, quotientTorClass_boundary, originalKernelClass_four,
    zero_comp]

theorem quotientTorClass_two_ne_zero : (2 : ℤ) • quotientTorClass ≠ 0 := by
  intro h
  exact originalKernelClass_two_ne_zero (by
    simpa only [Preadditive.zsmul_comp, quotientTorClass_boundary, zero_comp] using
      congrArg (fun t => t ≫ kernelComparisonDelta F quotientMap) h)

theorem originalTorClass_four : (4 : ℤ) • originalTorClass = 0 := by
  simp only [originalTorClass, ← Preadditive.zsmul_comp, quotientTorClass_four, zero_comp]

theorem originalTorClass_two_ne_zero : (2 : ℤ) • originalTorClass ≠ 0 := by
  intro h
  exact quotientTorClass_two_ne_zero (by
    simpa only [Preadditive.zsmul_comp, originalTorClass_projection, zero_comp] using
      congrArg (fun t => t ≫ T₁.map torsionProjection) h)

theorem quotientTorClass_coefficient_scalar (r : ℤ) :
    quotientTorClass ≫ ((Tor M 1).map (r • 𝟙 T)).app Q₄ = r • quotientTorClass := by
  apply (cancel_mono (torFirstKernelComparisonIso T quotientMap).hom).1
  simp only [Category.assoc, torFirstKernelComparisonIso_coefficient_zsmul,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, comp_id]

theorem originalTorClass_coefficient_scalar (r : ℤ) :
    originalTorClass ≫ ((Tor M 1).map (r • 𝟙 T)).app T = r • originalTorClass := by
  rw [originalTorClass, Category.assoc,
    ((Tor M 1).map (r • 𝟙 T)).naturality torsionInclusion,
    ← Category.assoc, quotientTorClass_coefficient_scalar, Preadditive.zsmul_comp]

theorem originalTorClass_input_scalar (r : ℤ) :
    originalTorClass ≫ T₁.map (r • 𝟙 T) = r • originalTorClass := by
  haveI torInputAdditive : T₁.Additive := by
    change (F.leftDerived 1).Additive
    infer_instance
  simp only [Functor.map_zsmul, Functor.map_id, Preadditive.comp_zsmul, comp_id]

theorem coefficientFour_nonzero : (4 : ℤ) • 𝟙 T ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : S)
  change (4 : ℤ) • (1 : S) = 0 at hv
  have hf := congrArg TrivSqZeroExt.fst hv
  norm_num [TrivSqZeroExt.fst_smul] at hf

theorem torCoefficientFour_not_mono : ¬ Mono (((Tor M 1).map ((4 : ℤ) • 𝟙 T)).app T) := by
  intro h
  haveI coefficientMono := h
  apply originalTorClass_ne_zero
  apply (cancel_mono (((Tor M 1).map ((4 : ℤ) • 𝟙 T)).app T)).1
  simp only [originalTorClass_coefficient_scalar, originalTorClass_four, zero_comp]

example : originalKernelClass ≠ 0 := originalKernelClass_ne_zero
example : originalKernelClass ≫ F.map (kernel.ι quotientMap) = 0 := originalKernelClass_ambient_zero
example : originalTorClass ≠ 0 := originalTorClass_ne_zero
example : originalTorElement ≠ 0 := originalTorElement_ne_zero
example : quotientTorClass ≫ LDdelta F 0 quotientSequence quotientSequence_shortExact ≫
    F.fromLeftDerivedZero.app Z ≫ (ρ_ T).hom = nilpotentPoint :=
  quotientTorClass_fourSequence_read
example : polynomialObstructionClass ≠ 0 := polynomialObstructionClass_ne_zero
example : polynomialKernelClass ≠ 0 := polynomialKernelClass_ne_zero
example : polynomialKernelElement ≠ 0 := polynomialKernelElement_ne_zero
example : kernelComparison coefficientMap F polynomialKernelElement = 0 :=
  polynomialKernelElement_comparison_zero
example : ¬ IsIso (kernelComparison coefficientMap F) := polynomialComparison_not_isIso
example : ¬ PreservesLimit (parallelPair coefficientMap 0) F := polynomialKernel_not_preserved
example : ¬ IsZero (T₁.obj T) := originalTorObject_not_isZero
example : (4 : ℤ) • originalTorClass = 0 := originalTorClass_four
example : (2 : ℤ) • originalTorClass ≠ 0 := originalTorClass_two_ne_zero
example : originalTorClass ≫ ((Tor M 1).map ((4 : ℤ) • 𝟙 T)).app T = 0 := by
  rw [originalTorClass_coefficient_scalar, originalTorClass_four]
example : originalTorClass ≫ T₁.map ((2 : ℤ) • 𝟙 T) ≠ 0 := by
  rw [originalTorClass_input_scalar]
  exact originalTorClass_two_ne_zero
example : (4 : ℤ) • 𝟙 T ≠ 0 := coefficientFour_nonzero
example : ¬ Mono (((Tor M 1).map ((4 : ℤ) • 𝟙 T)).app T) := torCoefficientFour_not_mono

end MathlibExtTest.PolynomialSquareZeroNonzeroTor
