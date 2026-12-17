/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikovCoefficientSpectralSequence
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovIntegerTests
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Coefficients on a finite Postnikov spectral sequence

An unbounded-below zero-differential complex of `ℤ/4` modules supplies the input.
Integer scalar transformations of the coefficient functor act on its spectral
sequence. The E₂ class has readout one; coefficient two gives two and its square
gives zero, while coefficient three gives three. The ordinary chart takes values
in `R⁰F(H⁰(X))`, and the successor-homology squares are checked at pages two,
three and four.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovFullCoefficient

open CategoryTheory CategoryTheory.Limits ComposableArrows HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- Scalar multiplication is a natural transformation of the coefficient
functor, on the coefficient functor. -/
def coefficient (n : ℕ) : F ⟶ F := n • 𝟙 F

/-- The bounded derived coefficient map is computed by its native
additive map on natural transformations. -/
theorem coefficient_derivedPlus (n : ℕ) :
    (coefficient n).rightDerivedFunctorPlus = n • 𝟙 F.rightDerivedFunctorPlus := by
  have h := (NatTrans.rightDerivedFunctorPlusAddMonoidHom
    (F₁ := F) (F₂ := F)).map_nsmul (𝟙 F) n
  simpa only [coefficient, NatTrans.rightDerivedFunctorPlus_id] using h

/-- Coefficient composition is the product of the integer scalars. -/
theorem coefficient_comp (m n : ℕ) : coefficient m ≫ coefficient n = coefficient (m * n) := by
  simp only [coefficient, nsmul_comp, comp_nsmul, Category.id_comp, smul_smul]

/-- Every coefficient object is a `ℤ/4` module, so coefficient four is zero. -/
theorem coefficient_four : coefficient 4 = 0 := by
  apply NatTrans.ext
  funext N
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : ℕ) • (x : N) = 0
  rw [← Nat.cast_smul_eq_nsmul R]
  simp only [show (4 : R) = 0 from by decide, zero_smul]

/-- Coefficient two is nonzero on the regular residue module. -/
theorem coefficient_two_ne_zero : coefficient 2 ≠ 0 := by
  intro h
  have hx := congrArg (fun τ : F ⟶ F => (τ.app M).hom (1 : R)) h
  change (2 : ℕ) • (1 : R) = 0 at hx
  exact (by decide : (2 : R) ≠ 0) (by simpa only [nsmul_eq_mul, mul_one] using hx)

/-- Coefficient two is distinct from the identity on the same coefficient object. -/
theorem coefficient_two_ne_id : coefficient 2 ≠ 𝟙 F := by
  intro h
  have hx := congrArg (fun τ : F ⟶ F => (τ.app M).hom (1 : R)) h
  change (2 : ℕ) • (1 : R) = 1 at hx
  exact (by decide : (2 : R) ≠ 1) (by simpa only [nsmul_eq_mul, mul_one] using hx)

/-- Coefficient two kills the nonzero element two on the regular residue module. -/
theorem coefficient_two_kernel : ((coefficient 2).app M).hom (2 : R) = 0 := by
  change (2 : ℕ) • (2 : R) = 0
  decide

/-- The coefficient transformation is noninvertible. -/
theorem coefficient_two_not_isIso : ¬ IsIso (coefficient 2) := by
  intro h
  letI := h
  have hi : Function.Injective ((coefficient 2).app M).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have he : ((coefficient 2).app M).hom (2 : R) =
      ((coefficient 2).app M).hom 0 :=
    coefficient_two_kernel.trans (((coefficient 2).app M).hom.map_zero).symm
  have hx : (2 : R) = 0 := hi he
  exact (by decide : (2 : R) ≠ 0) hx

/-- The coefficient action is a full spectral-sequence endomorphism
of the unbounded-below input. -/
def full (n : ℕ) : spectralSequence F A ⟶ spectralSequence F A :=
  coefficientSpectralSequenceMap (coefficient n) A

private theorem cohomology_scalar (n : ℕ) (k : ℤ) (a : ComposableArrows ℤ 1) :
    ((cohomologyCoefficientMap (coefficient n) A).hom k).app a =
      n • 𝟙 ((I.H k).obj a) := by
  let S := (spectralObjectFunctor (C := C)).obj A
  change ((DerivedCategory.Plus.homologyFunctor D 0).shift k).map
    ((coefficient n).rightDerivedFunctorPlus.app (S.ω₁.obj a)) = n • 𝟙 _
  rw [coefficient_derivedPlus]
  change ((DerivedCategory.Plus.homologyFunctor D 0).shift k).map (n • 𝟙 _) = n • 𝟙 _
  rw [Functor.map_nsmul, Functor.map_id]

private theorem shortComplex_scalar (n : ℕ) {i j k l : ℤ}
    (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l)
    (n₀ n₁ n₂ : ℤ) (h₁ : n₀ + 1 = n₁) (h₂ : n₁ + 1 = n₂) :
    CategoryTheory.Abelian.SpectralObject.Hom.shortComplexMap
        (cohomologyCoefficientMap (coefficient n) A) f₁ f₂ f₃ n₀ n₁ n₂ h₁ h₂ =
      n • 𝟙 (I.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ h₁ h₂) := by
  apply ShortComplex.Hom.ext
  · exact cohomology_scalar n n₀ (mk₁ f₃)
  · exact cohomology_scalar n n₁ (mk₁ f₂)
  · exact cohomology_scalar n n₂ (mk₁ f₁)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Every page map is scalar multiplication on that same page. -/
theorem full_page_scalar (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    (full n).hom r hr = n • 𝟙 ((spectralSequence F A).page r hr) := by
  change (coefficientSpectralSequenceMap (coefficient n) A).hom r hr = n • 𝟙 _
  rw [coefficientSpectralSequenceMap_hom]
  apply HomologicalComplex.Hom.ext
  funext pq
  let data := CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt
  change CategoryTheory.Abelian.SpectralObject.Hom.EMap
    (cohomologyCoefficientMap (coefficient n) A)
    (homOfLE (data.le₀₁ r pq hr)) (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq hr))
    (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) = n • 𝟙 _
  rw [CategoryTheory.Abelian.SpectralObject.Hom.EMap, shortComplex_scalar]
  change (ShortComplex.homologyFunctor D).map (n • 𝟙 _) = n • 𝟙 _
  rw [Functor.map_nsmul, Functor.map_id]

/-- Functor-coefficient scaling agrees with the previously constructed input
scaling at the `(0,0)` second-page position. -/
theorem full_page00_eq_original (n : ℕ) :
    ((full n).hom 2).f (0, 0) = pageCoefficientMap n := by
  rw [pageCoefficientMap_eq]
  have h := congrArg (fun f => f.f (0, 0)) (full_page_scalar n 2 (le_refl _))
  simpa only [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f] using h

/-- The raw cycle/quotient class is read after the full-map action. -/
theorem full_class_read (n : ℕ) :
    pageReader.hom ((((full n).hom 2).f (0, 0)).hom pageClass) = (n : R) := by
  rw [full_page00_eq_original, pageCoefficientMap_eq]
  change pageReader.hom (n • pageClass) = (n : R)
  rw [map_nsmul, pageClass_read]
  simp only [nsmul_eq_mul, mul_one]

/-- The E₂ class is nonzero in the input spectral sequence. -/
theorem original_class_ne_zero : pageClass ≠ 0 := by
  intro h
  have hx := pageClass_read
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 1) hx

/-- The nonidentity coefficient-two action has readout two on the class. -/
theorem full_two_read : pageReader.hom ((((full 2).hom 2).f (0, 0)).hom pageClass) = (2 : R) :=
  full_class_read 2

/-- The doubled class is still nonzero. -/
theorem full_two_class_ne_zero : (((full 2).hom 2).f (0, 0)).hom pageClass ≠ 0 := by
  intro h
  have hx := full_two_read
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 2) hx

/-- Coefficient three gives a distinct nonzero residue readout. -/
theorem full_three_read :
    pageReader.hom ((((full 3).hom 2).f (0, 0)).hom pageClass) = (3 : R) := full_class_read 3

/-- Two full coefficient-two actions kill the second-page component. -/
theorem full_two_page_square :
    ((full 2 ≫ full 2).hom 2).f (0, 0) = 0 := by
  change ((full 2).hom 2).f (0, 0) ≫ ((full 2).hom 2).f (0, 0) = 0
  simp only [full_page00_eq_original]
  exact pageTwoSquared

/-- The full coefficient-two square sends the class to zero. -/
theorem full_two_twice_class_zero :
    (((full 2).hom 2).f (0, 0)).hom
      ((((full 2).hom 2).f (0, 0)).hom pageClass) = 0 := by
  simpa using ConcreteCategory.congr_hom full_two_page_square pageClass

/-- The same ordinary E₂ chart supplies the `R⁰F(H⁰(A))` term. -/
abbrev ordinaryTerm := (F.rightDerived 0).obj ((DerivedCategory.homologyFunctor C 0).obj A)

/-- The ordinary term is identified by the adjacent-interval E₂ chart. -/
abbrev ordinaryIso := pageTwoRightDerivedIso F A 0 0

/-- The raw E₂ class is transported through the ordinary chart. -/
def ordinaryClass : ordinaryTerm := ordinaryIso.hom.hom pageClass

/-- The ordinary reader uses the independent class detector and the
inverse of the ordinary chart. -/
def ordinaryReader : ordinaryTerm ⟶ F.obj M := ordinaryIso.inv ≫ pageReader

/-- The ordinary class has the unit readout. -/
theorem ordinaryClass_read : ordinaryReader.hom ordinaryClass = (1 : R) := by
  change (ordinaryIso.hom ≫ ordinaryIso.inv ≫ pageReader).hom pageClass = 1
  rw [Iso.hom_inv_id_assoc]
  exact pageClass_read

/-- The same class is nonzero in the ordinary derived-functor term. -/
theorem ordinaryClass_ne_zero : ordinaryClass ≠ 0 := by
  intro h
  have hx := ordinaryClass_read
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 1) hx

/-- The ordinary coefficient map commutes with the E₂ detector. -/
theorem ordinary_coefficient_reader (n : ℕ) :
    ordinaryIso.hom ≫ ((coefficient n).rightDerived 0).app
      ((DerivedCategory.homologyFunctor C 0).obj A) ≫ ordinaryReader =
        ((full n).hom 2).f (0, 0) ≫ pageReader := by
  have h := coefficientSpectralSequenceMap_ordinary (coefficient n) A 0 0
  simp only [ordinaryReader, Category.assoc]
  rw [← reassoc_of% h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The ordinary `R⁰` coefficient action reads the same residue scalar on the same class. -/
theorem ordinary_coefficient_read (n : ℕ) :
    ordinaryReader.hom ((((coefficient n).rightDerived 0).app
      ((DerivedCategory.homologyFunctor C 0).obj A)).hom ordinaryClass) = (n : R) := by
  have h := ConcreteCategory.congr_hom (ordinary_coefficient_reader n) pageClass
  calc
    _ = pageReader.hom ((((full n).hom 2).f (0, 0)).hom pageClass) := by
      simpa only [ordinaryClass, ModuleCat.comp_apply] using h
    _ = (n : R) := full_class_read n

/-- The ordinary coefficient-two action has a nonzero readout two. -/
theorem ordinary_two_read :
    ordinaryReader.hom ((((coefficient 2).rightDerived 0).app
      ((DerivedCategory.homologyFunctor C 0).obj A)).hom ordinaryClass) = (2 : R) :=
  ordinary_coefficient_read 2

/-- The ordinary coefficient-two action preserves a nonzero class. -/
theorem ordinary_two_class_ne_zero :
    (((coefficient 2).rightDerived 0).app
      ((DerivedCategory.homologyFunctor C 0).obj A)).hom ordinaryClass ≠ 0 := by
  intro h
  have hx := ordinary_two_read
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 2) hx

/-- The successor-homology compatibility of the coefficient morphism. -/
theorem full_native_successor (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    HomologicalComplex.homologyMap ((full n).hom r hr) pq ≫
        ((spectralSequence F A).iso r (r + 1) pq rfl hr).hom =
      ((spectralSequence F A).iso r (r + 1) pq rfl hr).hom ≫
        ((full n).hom (r + 1) (by omega)).f pq :=
  (full n).comm r (r + 1) pq rfl hr

/-- The successor-homology square has the computed scalar actions on both pages. -/
theorem full_scalar_successor (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    (n • 𝟙 (((spectralSequence F A).page r hr).homology pq)) ≫
        ((spectralSequence F A).iso r (r + 1) pq rfl hr).hom =
      ((spectralSequence F A).iso r (r + 1) pq rfl hr).hom ≫
        (n • 𝟙 (((spectralSequence F A).page (r + 1) (by omega)).X pq)) := by
  have h := full_native_successor n r hr pq
  change (HomologicalComplex.homologyFunctor D _ pq).map ((full n).hom r hr) ≫
      ((spectralSequence F A).iso r (r + 1) pq rfl hr).hom =
    ((spectralSequence F A).iso r (r + 1) pq rfl hr).hom ≫
      ((full n).hom (r + 1) (by omega)).f pq at h
  rw [full_page_scalar, full_page_scalar] at h
  simpa only [Functor.map_nsmul, Functor.map_id,
    HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f] using h

/-- The nonidentity coefficient-two map satisfies the second-to-third-page square. -/
theorem successor_two_00 :
    HomologicalComplex.homologyMap ((full 2).hom 2) (0, 0) ≫
        ((spectralSequence F A).iso 2 3 (0, 0)).hom =
      ((spectralSequence F A).iso 2 3 (0, 0)).hom ≫ ((full 2).hom 3).f (0, 0) :=
  full_native_successor 2 2 (by decide) (0, 0)

/-- The coefficient-three map also satisfies the third-to-fourth-page square. -/
theorem successor_three_00 :
    HomologicalComplex.homologyMap ((full 3).hom 3) (0, 0) ≫
        ((spectralSequence F A).iso 3 4 (0, 0)).hom =
      ((spectralSequence F A).iso 3 4 (0, 0)).hom ≫ ((full 3).hom 4).f (0, 0) :=
  full_native_successor 3 3 (by decide) (0, 0)

/-- Full coefficient maps compose as spectral-sequence morphisms. -/
theorem full_comp (m n : ℕ) : full m ≫ full n = full (m * n) := by
  rw [full, full, ← coefficientSpectralSequenceMap_comp, coefficient_comp]

/-- Coefficient one is the identity morphism on the same full spectral sequence. -/
theorem full_one : full 1 = 𝟙 (spectralSequence F A) := by
  simp only [full, coefficient, one_nsmul, coefficientSpectralSequenceMap_id]

/-- The two nonidentity coefficients compose as the coefficient-six morphism. -/
theorem full_two_three : full 2 ≫ full 3 = full 6 := full_comp 2 3

/-- Their composite has residue readout two on the class. -/
theorem full_two_three_read :
    pageReader.hom ((((full 2 ≫ full 3).hom 2).f (0, 0)).hom pageClass) = (2 : R) := by
  calc
    _ = pageReader.hom ((((full 6).hom 2).f (0, 0)).hom pageClass) :=
      congrArg (fun φ => pageReader.hom (((φ.hom 2).f (0, 0)).hom pageClass)) full_two_three
    _ = (6 : R) := full_class_read 6
    _ = (2 : R) := by decide

/-- The full morphism is distinct from the identity, as detected by the same E₂ class. -/
theorem full_two_ne_identity : full 2 ≠ 𝟙 (spectralSequence F A) := by
  intro h
  have hx := congrArg (fun φ : spectralSequence F A ⟶ spectralSequence F A =>
    pageReader.hom (((φ.hom 2).f (0, 0)).hom pageClass)) h
  have hi : pageReader.hom
      ((((𝟙 (spectralSequence F A)).hom 2).f (0, 0)).hom pageClass) = (1 : R) := by
    simpa using pageClass_read
  exact (by decide : (2 : R) ≠ 1) (full_two_read.symm.trans (hx.trans hi))

/-- Negative first degree is checked on the same full coefficient morphism. -/
theorem full_negative_position : ((full 2).hom 2).f (-1, 0) = 0 :=
  coefficientSpectralSequenceMap_negative (coefficient 2) A (-1) 0 (by decide)

end MathlibExtTest.FinitePostnikovFullCoefficient
