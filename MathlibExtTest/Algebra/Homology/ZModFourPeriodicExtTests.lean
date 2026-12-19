/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexAlternatingConst
public import MathlibExt.Algebra.Homology.TwoPeriodicProjectiveQuotient
public import MathlibExt.CategoryTheory.Abelian.Projective.TwoPeriodicExtQuotient
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic

/-!
# A periodic projective resolution over the integers modulo four

Multiplication by two on the free rank-one module over `ZMod 4` has image
equal to its kernel. Reduction to `ZMod 2` gives the original augmentation
of a native periodic projective resolution. Its positive Ext classes are
represented by the original reduction maps, and every Hom differential
vanishes because two acts by zero on the residue module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.TwoPeriodicComplexData
open MonoidalCategory TensorProduct

namespace MathlibExtTest.ZModFourPeriodic

abbrev R := ZMod 4
abbrev k := ZMod 2

/-- The actual ring map used for the residue module. -/
def reduction : R →+* k := ZMod.castHom (by decide : 2 ∣ 4) k

/-- The residue action is computed from the original ring map. -/
def residueAlgebra : Algebra R k := reduction.toAlgebra

attribute [local instance] residueAlgebra

abbrev regular : ModuleCat R := ModuleCat.of R R
abbrev residue : ModuleCat R := ModuleCat.of R k

@[simp] theorem reduction_two : reduction (2 : R) = 0 := by decide
@[simp] theorem reduction_one : reduction (1 : R) = 1 := reduction.map_one

/-- Multiplication by two on the original free module. -/
def double : regular ⟶ regular := ModuleCat.ofHom
  { toFun := fun x => (2 : R) * x
    map_add' := mul_add (2 : R)
    map_smul' := fun r x => mul_left_comm (2 : R) r x }

@[simp] theorem double_apply (x : R) : double x = (2 : R) * x := rfl

/-- Reduction, as a map of the original modules over `ZMod 4`. -/
def quotient : regular ⟶ residue := ModuleCat.ofHom
  { toFun := reduction
    map_add' := reduction.map_add
    map_smul' := fun r x => reduction.map_mul r x }

@[simp] theorem quotient_apply (x : R) : quotient x = reduction x := rfl

theorem quotient_surjective : Function.Surjective quotient :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

instance quotient_epi : Epi quotient :=
  (ModuleCat.epi_iff_surjective quotient).2 quotient_surjective

@[reassoc (attr := simp)]
theorem double_squared : double ≫ double = 0 := by
  ext x
  change (2 : R) * ((2 : R) * x) = 0
  rw [← mul_assoc, show (2 : R) * (2 : R) = 0 by decide, zero_mul]

@[reassoc (attr := simp)]
theorem double_quotient : double ≫ quotient = 0 := by
  ext x
  change reduction ((2 : R) * x) = 0
  rw [reduction.map_mul, reduction_two, zero_mul]

/-- The image-kernel equality is checked on the original four-element ring. -/
theorem double_exact : (ShortComplex.mk double double double_squared).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x : R, (2 : R) * x = 0 → ∃ y : R, (2 : R) * y = x
  decide

/-- The augmentation has the original multiplication-by-two image as kernel. -/
theorem quotient_exact : (ShortComplex.mk double quotient double_quotient).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x : R, reduction x = 0 → ∃ y : R, (2 : R) * y = x
  decide

/-- The two given terms and both differentials are the original free module and map. -/
def data : TwoPeriodicComplexData (ModuleCat R) :=
  ofEndomorphisms regular double double double_squared double_squared

instance data_projective₀ : Projective data.P₀ := by
  change Projective regular
  infer_instance

instance data_projective₁ : Projective data.P₁ := by
  change Projective regular
  infer_instance

theorem even_exact : data.evenShortComplex.Exact := double_exact
theorem odd_exact : data.oddShortComplex.Exact := double_exact

/-- The supplied residue quotient gives the native resolution, with no comparison input. -/
def resolution : ProjectiveResolution residue :=
  data.projectiveResolutionTo even_exact odd_exact quotient double_quotient quotient_exact

/-- The actual term chart retains the free module in either parity. -/
def termIso (n : ℕ) : resolution.complex.X n ≅ regular :=
  if h : Even n then data.termIsoEven n h else data.termIsoOdd n h

@[simp]
theorem resolution_π_zero : resolution.π.f 0 = data.termIsoZero.hom ≫ quotient :=
  data.augmentationTo_f_zero quotient double_quotient quotient_exact

/-- The original augmentation reads one as one. -/
theorem augmentation_unit : resolution.π.f 0 (data.termIsoZero.inv (1 : R)) = (1 : k) := by
  have h : data.termIsoZero.hom (data.termIsoZero.inv (1 : R)) = (1 : R) := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom data.termIsoZero.inv_hom_id (1 : R)
  rw [resolution_π_zero, ModuleCat.comp_apply, h, quotient_apply, reduction_one]

/-- The native smallness theorem supplies Ext in the actual module category. -/
theorem nativeHasExt : HasExt.{0} (ModuleCat.{0} R) :=
  hasExt_of_enoughProjectives

attribute [local instance] nativeHasExt

/-- Multiplication by a residue coefficient is an original module endomorphism. -/
def coefficient (x : k) : residue ⟶ residue := ModuleCat.ofHom
  { toFun := fun y => x * y
    map_add' := mul_add x
    map_smul' := fun r y => mul_left_comm x (reduction r) y }

@[simp] theorem coefficient_apply (x y : k) : coefficient x y = x * y := rfl

@[simp] theorem coefficient_zero : coefficient 0 = 0 := by ext x; exact zero_mul x
@[simp] theorem coefficient_one : coefficient 1 = 𝟙 residue := by ext x; exact one_mul x

theorem coefficient_comp (x y : k) : coefficient x ≫ coefficient y = coefficient (x * y) := by
  ext z
  change y * (x * z) = (x * y) * z
  rw [← mul_assoc, mul_comm y x]

/-- The original reduction map, followed by the chosen residue coefficient. -/
def representative (x : k) : regular ⟶ residue := quotient ≫ coefficient x

@[simp]
theorem representative_apply (x : k) (r : R) : representative x r = x * reduction r := rfl

@[simp] theorem representative_one : representative 1 = quotient := by
  rw [representative, coefficient_one, Category.comp_id]

@[simp] theorem representative_zero : representative 0 = 0 := by
  rw [representative, coefficient_zero, comp_zero]

theorem representative_add (x y : k) : representative (x + y) =
    representative x + representative y := by
  ext r
  exact add_mul x y (reduction r)

/-- Every map out of the free module retains its original value on one. -/
theorem hom_eq_representative (f : regular ⟶ residue) : f = representative (f (1 : R)) := by
  ext r
  have h := f.hom.map_smul r (1 : R)
  change f (r * 1) = reduction r * f (1 : R) at h
  simpa only [mul_one, representative_apply, mul_comm] using h

/-- Two acts by zero on every actual Hom coefficient, before taking Ext. -/
theorem double_comp_hom (f : regular ⟶ residue) : double ≫ f = 0 := by
  ext r
  have h := f.hom.map_smul (2 : R) r
  change f ((2 : R) * r) = reduction (2 : R) * f r at h
  simpa only [ModuleCat.comp_apply, double_apply, reduction_two, zero_mul] using h

/-- Every actual differential of the resolution is zero on residue Hom coefficients. -/
theorem complex_d_comp_hom (n : ℕ) (f : resolution.complex.X n ⟶ residue) :
    resolution.complex.d (n + 1) n ≫ f = 0 := by
  change data.complex.d (n + 1) n ≫ f = 0
  by_cases h : Even n
  · let e := data.termIsoEven n h
    let e' := data.termIsoOdd (n + 1) (by simpa only [Nat.even_add_one, not_not] using h)
    calc
      _ = (data.complex.d (n + 1) n ≫ e.hom) ≫ (e.inv ≫ f) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (e'.hom ≫ double) ≫ (e.inv ≫ f) := by rw [data.complex_d_even n h]
      _ = 0 := by rw [Category.assoc, double_comp_hom, comp_zero]
  · let e := data.termIsoOdd n h
    let e' := data.termIsoEven (n + 1) (by simpa only [Nat.even_add_one] using h)
    calc
      _ = (data.complex.d (n + 1) n ≫ e.hom) ≫ (e.inv ≫ f) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (e'.hom ≫ double) ≫ (e.inv ≫ f) := by rw [data.complex_d_odd n h]
      _ = 0 := by rw [Category.assoc, double_comp_hom, comp_zero]

/-- The original free-term representative defines a native Ext class in every positive degree. -/
def positiveClass (n : ℕ) (x : k) : Ext.{0} residue residue (n + 1) :=
  resolution.extMk ((termIso (n + 1)).hom ≫ representative x) (n + 2) rfl
    (complex_d_comp_hom (n + 1) _)

/-- No nonzero residue representative is a boundary in the actual resolution. -/
theorem positiveClass_eq_zero_iff (n : ℕ) (x : k) : positiveClass n x = 0 ↔ x = 0 := by
  rw [positiveClass, resolution.extMk_eq_zero_iff _ _ _ _ n rfl]
  constructor
  · rintro ⟨g, hg⟩
    have hf : (termIso (n + 1)).hom ≫ representative x = 0 :=
      hg.symm.trans (complex_d_comp_hom n g)
    have hx : representative x = 0 := by
      apply (cancel_epi (termIso (n + 1)).hom).1
      simpa only [comp_zero] using hf
    have h := ConcreteCategory.congr_hom hx (1 : R)
    simpa only [representative_apply, reduction_one, mul_one] using h
  · rintro rfl
    exact ⟨0, by simp only [representative_zero, comp_zero]⟩

@[simp] theorem positiveClass_zero (n : ℕ) : positiveClass n 0 = 0 :=
  (positiveClass_eq_zero_iff n 0).2 rfl

theorem positiveClass_add (n : ℕ) (x y : k) :
    positiveClass n (x + y) = positiveClass n x + positiveClass n y := by
  simpa only [positiveClass, representative_add, Preadditive.comp_add] using
    (resolution.add_extMk ((termIso (n + 1)).hom ≫ representative x)
      ((termIso (n + 1)).hom ≫ representative y) (n + 2) rfl
      (complex_d_comp_hom (n + 1) _) (complex_d_comp_hom (n + 1) _)).symm

/-- The additive class map is the original native extMk map, with no chosen class preimage. -/
def positiveClassMap (n : ℕ) : k →+ Ext.{0} residue residue (n + 1) where
  toFun := positiveClass n
  map_zero' := positiveClass_zero n
  map_add' := positiveClass_add n

theorem positiveClass_injective (n : ℕ) : Function.Injective (positiveClass n) := by
  intro x y h
  have hz : positiveClass n (x - y) = 0 := by
    change positiveClassMap n (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((positiveClass_eq_zero_iff n (x - y)).1 hz)

/-- Native extMk surjectivity and the free-term reader give all positive-degree classes. -/
theorem positiveClass_surjective (n : ℕ) : Function.Surjective (positiveClass n) := by
  intro α
  obtain ⟨f, hf, hα⟩ := resolution.extMk_surjective α (n + 2) rfl
  let g : regular ⟶ residue := (termIso (n + 1)).inv ≫ f
  have he : (termIso (n + 1)).hom ≫ representative (g (1 : R)) = f := by
    rw [← hom_eq_representative g]
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨g (1 : R), ?_⟩
  change resolution.extMk _ (n + 2) rfl _ = α
  rw [he]
  exact hα

/-- The computed positive Ext group is the original two-element residue group. -/
def positiveExtEquiv (n : ℕ) : k ≃+ Ext.{0} residue residue (n + 1) :=
  AddEquiv.ofBijective (positiveClassMap n)
    ⟨positiveClass_injective n, positiveClass_surjective n⟩

@[simp] theorem positiveExtEquiv_apply (n : ℕ) (x : k) :
    positiveExtEquiv n x = positiveClass n x := rfl

/-- The original residue unit is nonzero in every positive Ext degree. -/
theorem positiveClass_one_ne_zero (n : ℕ) : positiveClass n 1 ≠ 0 := by
  intro h
  exact one_ne_zero ((positiveClass_eq_zero_iff n 1).1 h)

/-- Coefficient composition is computed on the original free-term representative. -/
theorem representative_coefficient (x y : k) :
    representative x ≫ coefficient y = representative (x * y) := by
  simp only [representative, Category.assoc, coefficient_comp]

/-- Actual Yoneda composition with a degree-zero coefficient map retains the original product. -/
theorem positiveClass_comp_coefficient (n : ℕ) (x y : k) :
    (positiveClass n x).comp (Ext.mk₀ (coefficient y)) (add_zero (n + 1)) =
      positiveClass n (x * y) := by
  simpa only [positiveClass, Category.assoc, representative_coefficient] using
    resolution.extMk_comp_mk₀ ((termIso (n + 1)).hom ≫ representative x) (n + 2) rfl
      (complex_d_comp_hom (n + 1) _) (coefficient y)

/-- The original scalar map on the free terms, before passing to the residue or Ext. -/
def scale (a : R) : regular ⟶ regular := ModuleCat.ofHom
  { toFun := fun r => a * r
    map_add' := mul_add a
    map_smul' := fun r x => mul_left_comm a r x }

@[simp] theorem scale_apply (a r : R) : scale a r = a * r := rfl

/-- Scalar term maps commute with both original periodic differentials. -/
def dataHom (a : R) : Hom data data where
  f₀ := scale a
  f₁ := scale a
  comm₀₁ := by ext r; exact mul_left_comm a (2 : R) r
  comm₁₀ := by ext r; exact mul_left_comm a (2 : R) r

theorem scale_quotient (a : R) : quotient ≫ coefficient (reduction a) = scale a ≫ quotient := by
  ext r
  exact (reduction.map_mul a r).symm

/-- The general supplied-quotient API gives the actual native resolution morphism. -/
def resolutionHom (a : R) : ProjectiveResolution.Hom resolution resolution
    (coefficient (reduction a)) :=
  (dataHom a).projectiveResolutionToHom even_exact odd_exact even_exact odd_exact
    quotient double_quotient quotient_exact quotient double_quotient quotient_exact
    (coefficient (reduction a)) (scale_quotient a)

@[simp] theorem resolutionHom_hom (a : R) :
    (resolutionHom a).hom = (dataHom a).complexMap := rfl

@[reassoc]
theorem resolutionHom_component (a : R) (n : ℕ) :
    (resolutionHom a).hom.f n ≫ (termIso n).hom = (termIso n).hom ≫ scale a := by
  rw [resolutionHom_hom]
  by_cases h : Even n
  · simpa only [termIso, dif_pos h] using (dataHom a).complexMap_even n h
  · simpa only [termIso, dif_neg h] using (dataHom a).complexMap_odd n h

theorem scale_representative (a : R) (x : k) :
    scale a ≫ representative x = representative (reduction a * x) := by
  ext r
  change x * reduction (a * r) = (reduction a * x) * reduction r
  rw [reduction.map_mul, ← mul_assoc, mul_comm x (reduction a)]

/-- Actual source Yoneda naturality is earned from that native augmented resolution morphism. -/
theorem positiveClass_source (n : ℕ) (a : R) (x : k) :
    (Ext.mk₀ (coefficient (reduction a))).comp (positiveClass n x) (zero_add (n + 1)) =
      positiveClass n (reduction a * x) := by
  have h := CategoryTheory.ProjectiveResolution.mk₀_comp_extMk
    ((termIso (n + 1)).hom ≫ representative x) (n + 2) rfl
    (complex_d_comp_hom (n + 1) _) (resolutionHom a)
  have he : (resolutionHom a).hom.f (n + 1) ≫
      ((termIso (n + 1)).hom ≫ representative x) =
        (termIso (n + 1)).hom ≫ representative (reduction a * x) := by
    rw [← Category.assoc, resolutionHom_component, Category.assoc, scale_representative]
  simpa only [positiveClass, he] using h

/-- Multiplication by three is a nonidentity source map even though its residue action is one. -/
theorem scale_three_ne_id : scale 3 ≠ 𝟙 regular := by
  intro h
  have h₁ := ConcreteCategory.congr_hom h (1 : R)
  have : (3 : R) = 1 := by simpa only [scale_apply, mul_one, ModuleCat.id_apply] using h₁
  exact (by decide : (3 : R) ≠ 1) this

/-- The original zero-degree coefficient map together with the positive native classes. -/
def allDegreeClass : (n : ℕ) → k → Ext.{0} residue residue n
  | 0, x => Ext.mk₀ (coefficient x)
  | n + 1, x => positiveClass n x

/-- Nonvanishing includes the native degree-zero Hom class, without a homology comparison input. -/
theorem allDegreeClass_one_ne_zero (n : ℕ) : allDegreeClass n 1 ≠ 0 := by
  cases n with
  | zero =>
    rw [allDegreeClass, Ext.mk₀_eq_zero_iff]
    intro h
    have h₁ := ConcreteCategory.congr_hom h (1 : k)
    have : (1 : k) = 0 := by simpa only [coefficient_apply, one_mul] using h₁
    exact one_ne_zero this
  | succ n => exact positiveClass_one_ne_zero n

/-- The residue embeds as the original nonzero ideal generated by two. -/
def idealLift (x : k) : R := if x = 0 then 0 else 2

def injection : residue ⟶ regular := ModuleCat.ofHom
  { toFun := idealLift
    map_add' := by
      have h : ∀ x y : k, idealLift (x + y) = idealLift x + idealLift y := by decide
      exact h
    map_smul' := by
      have h : ∀ r : R, ∀ x : k,
          idealLift (reduction r * x) = r * idealLift x := by decide
      exact h }

@[simp] theorem injection_one : injection (1 : k) = (2 : R) := by decide

theorem injection_injective : Function.Injective injection := by
  change Function.Injective idealLift
  decide

instance injection_mono : Mono injection :=
  (ModuleCat.mono_iff_injective injection).2 injection_injective

/-- The tensor witness uses the original residue unit in both factors. -/
def tensorWitness : residue ⊗ residue := (1 : k) ⊗ₜ[R] (1 : k)

/-- The native multiplication map detects the original tensor witness. -/
def tensorReader : residue ⊗ residue ⟶ residue := ModuleCat.ofHom (LinearMap.mul' R k)

theorem tensorReader_witness : tensorReader tensorWitness = (1 : k) := by
  change (1 : k) * (1 : k) = (1 : k)
  exact one_mul _

theorem tensorWitness_ne_zero : tensorWitness ≠ 0 := by
  intro h
  have h₀ : tensorReader tensorWitness = 0 := by
    rw [h]
    exact tensorReader.hom.map_zero
  rw [tensorReader_witness] at h₀
  exact one_ne_zero h₀

/-- Tensoring the actual ideal inclusion kills the nonzero original tensor witness. -/
theorem tensor_injection_witness : (residue ◁ injection) tensorWitness = 0 := by
  rw [tensorWitness, ModuleCat.MonoidalCategory.whiskerLeft_apply, injection_one]
  have h₂ : (2 : R) • (1 : k) = 0 := by
    change reduction (2 : R) * (1 : k) = 0
    rw [reduction_two, zero_mul]
  calc
    (1 : k) ⊗ₜ[R] (2 : R) = (1 : k) ⊗ₜ[R] ((2 : R) • (1 : R)) := by
      rw [smul_eq_mul, mul_one]
    _ = ((2 : R) • (1 : k)) ⊗ₜ[R] (1 : R) := by
      exact TensorProduct.tmul_smul (2 : R) (1 : k) (1 : R)
    _ = 0 := by rw [h₂, TensorProduct.zero_tmul]

theorem tensor_injection_not_injective : ¬ Function.Injective (residue ◁ injection) := by
  intro h
  apply tensorWitness_ne_zero
  apply h
  rw [tensor_injection_witness, (residue ◁ injection).hom.map_zero]

/-- The actual ideal inclusion and tensor witness prove nonflatness over the original ring. -/
theorem residue_not_flat : ¬ Module.Flat R residue := by
  intro h
  letI := h
  exact tensor_injection_not_injective
    (Module.Flat.lTensor_preserves_injective_linearMap
      (M := residue) injection.hom injection_injective)

example : positiveClass 0 1 ≠ 0 := positiveClass_one_ne_zero 0
example : positiveClass 1 1 ≠ 0 := positiveClass_one_ne_zero 1
example (n : ℕ) : positiveClass n 0 = 0 := positiveClass_zero n
example (n : ℕ) : allDegreeClass n 1 ≠ 0 := allDegreeClass_one_ne_zero n
example (n : ℕ) : (positiveClass n 1).comp (Ext.mk₀ (coefficient 1)) (add_zero (n + 1)) =
    positiveClass n 1 := by rw [positiveClass_comp_coefficient, one_mul]
example (n : ℕ) : (positiveClass n 1).comp (Ext.mk₀ (coefficient 0)) (add_zero (n + 1)) = 0 := by
  rw [positiveClass_comp_coefficient, mul_zero, positiveClass_zero]
example (n : ℕ) : (Ext.mk₀ (coefficient (reduction 2))).comp (positiveClass n 1)
    (zero_add (n + 1)) = 0 := by
  rw [positiveClass_source, reduction_two, zero_mul, positiveClass_zero]
example (n : ℕ) : (Ext.mk₀ (coefficient (reduction 3))).comp (positiveClass n 1)
    (zero_add (n + 1)) = positiveClass n 1 := by
  rw [positiveClass_source, show reduction (3 : R) = (1 : k) by decide, one_mul]
example : injection (1 : k) ≠ 0 := by rw [injection_one]; decide
example : ¬ Module.Flat R residue := residue_not_flat

end MathlibExtTest.ZModFourPeriodic
