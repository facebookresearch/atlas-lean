/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.SplitMaps
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.IdentityCoefficientTorsor
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsorNaturality
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integral polynomial clients for actual framed-map torsors

The target coefficient module is `ℤ[X]` restricted along evaluation at zero.
It is nonflat over `ℤ[X]`: the nonzero scalar `X` annihilates its coefficient
one. The zero coefficient map gives an actual, noninjective relative map
between the two split extensions.

The native target-valued polynomial derivation translates that relative map,
moving `(X,0)` to `(X,1)`. Its actual vector difference is one on `X`.
Two target shifts move the pair to `(X,2)`, and the negative target shift
recovers the reference map. The relative map itself remains noninjective.
-/

@[expose] public section
noncomputable section

open CategoryTheory CommAlgCat CommAlgCat.FramedSquareZeroExtension
open scoped ModuleCat.Algebra

namespace MathlibExtTest.FramedMapDerivationTorsors

abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (Polynomial ℤ)
abbrev M : ModuleCat ↥S := ModuleCat.of ↥S (Polynomial ℤ)

/-- The actual algebra endomap used to restrict the target coefficients. -/
def zeroBase : S ⟶ S := CommAlgCat.ofHom (Polynomial.aeval (0 : Polynomial ℤ))

abbrev N : ModuleCat ↥S := (ModuleCat.restrictScalars zeroBase.hom.toRingHom).obj M
abbrev sourceExtension : FramedSquareZeroExtension S M := split S M
abbrev targetExtension : FramedSquareZeroExtension S N := split S N

/-- The nonzero indeterminate annihilates coefficient one in the actual restricted module. -/
theorem coefficient_X_one : (Polynomial.X : ↥S) • (1 : N.carrier) = 0 := by
  change Polynomial.aeval (0 : Polynomial ℤ) Polynomial.X * (1 : Polynomial ℤ) = 0
  simp

/-- The target coefficient module is nonflat over the residue polynomial algebra. -/
theorem coefficient_not_flat : ¬ Module.Flat ↥S N.carrier := by
  intro h
  let : Module.Flat ↥S N.carrier := h
  have hr : IsRegular (Polynomial.X : ↥S) := IsRegular.of_ne_zero Polynomial.X_ne_zero
  have hzero : (1 : N.carrier) = 0 := hr.smul_eq_zero_iff_right.mp coefficient_X_one
  exact one_ne_zero hzero

/-- The native polynomial derivation into the exact nonflat target coefficient module. -/
def derivative : Derivation ℤ ↥S N.carrier := Polynomial.mkDerivation ℤ (1 : N.carrier)

/-- The actual restricted action evaluates the formal derivative at zero. -/
@[simp]
theorem derivative_apply (p : Polynomial ℤ) : derivative p = zeroBase.hom p.derivative := by
  change Polynomial.mkDerivation ℤ (1 : N.carrier) p = zeroBase.hom p.derivative
  rw [Polynomial.mkDerivation_apply]
  change zeroBase.hom p.derivative * (1 : Polynomial ℤ) = zeroBase.hom p.derivative
  exact mul_one _

/-- The native target-valued derivation has coefficient one on the indeterminate. -/
@[simp]
theorem derivative_X : derivative Polynomial.X = (1 : N.carrier) := by
  rw [derivative_apply, Polynomial.derivative_X, map_one]

/-- The square of the indeterminate has zero derivative in these actual coefficients. -/
theorem derivative_X_sq : derivative ((Polynomial.X : ↥S) ^ 2) = 0 := by
  have h := derivative.leibniz (Polynomial.X : ↥S) Polynomial.X
  simpa only [← pow_two, derivative_X, coefficient_X_one, zero_add] using h

/-- An arbitrary noninvertible coefficient map, here the zero map into a nonflat module. -/
def zeroCoefficient : M.carrier →ₗ[↥S] N.carrier := 0

/-- The actual native coefficient reference map between the two split extensions. -/
def reference : RelativeHom zeroCoefficient sourceExtension targetExtension :=
  RelativeHom.splitMap zeroCoefficient

/-- The translated actual relative map furnished by the general derivation torsor. -/
def translated : RelativeHom zeroCoefficient sourceExtension targetExtension :=
  RelativeHom.splitTranslate zeroCoefficient derivative

/-- The reference keeps the polynomial coordinate and kills the entire source kernel. -/
@[simp]
theorem reference_apply (p m : Polynomial ℤ) :
    reference.hom.hom ((p, m) : ↥sourceExtension.E) = ((p, 0) : ↥targetExtension.E) := by
  simpa only [zeroCoefficient, LinearMap.zero_apply,
    TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk] using
    RelativeHom.splitMap_apply zeroCoefficient ((p, m) : ↥sourceExtension.E)

/-- The translation keeps the polynomial coordinate and adds its native target-valued derivative. -/
@[simp]
theorem translated_apply (p m : Polynomial ℤ) :
    translated.hom.hom ((p, m) : ↥sourceExtension.E) =
      ((p, derivative p) : ↥targetExtension.E) := by
  simpa only [zeroCoefficient, LinearMap.zero_apply, zero_add,
    TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk] using
    RelativeHom.splitTranslate_apply zeroCoefficient derivative ((p, m) : ↥sourceExtension.E)

/-- The indeterminate is moved by the actual target kernel coefficient one. -/
theorem translated_variable :
    translated.hom.hom ((Polynomial.X, 0) : ↥sourceExtension.E) =
      ((Polynomial.X, 1) : ↥targetExtension.E) := by
  rw [translated_apply, derivative_X]

/-- The actual relative translation is distinct from its native coefficient reference map. -/
theorem translated_ne_reference : translated ≠ reference := by
  intro h
  have hv := congrArg (fun r : RelativeHom zeroCoefficient sourceExtension targetExtension =>
    (r.hom.hom ((Polynomial.X, 0) : ↥sourceExtension.E)).snd) h
  rw [translated_variable, reference_apply] at hv
  exact one_ne_zero hv

/-- The coefficient reference map is actually noninjective. -/
theorem reference_not_injective : ¬ Function.Injective reference.hom.hom := by
  intro h
  have hv : reference.hom.hom ((0, 1) : ↥sourceExtension.E) =
      reference.hom.hom ((0, 0) : ↥sourceExtension.E) := by
    simp only [reference_apply]
  exact one_ne_zero (congrArg TrivSqZeroExt.snd (h hv))

/-- The translated relative map remains noninjective, despite the free torsor action. -/
theorem translated_not_injective : ¬ Function.Injective translated.hom.hom := by
  intro h
  have hv : translated.hom.hom ((0, 1) : ↥sourceExtension.E) =
      translated.hom.hom ((0, 0) : ↥sourceExtension.E) := by
    simp only [translated_apply]
  exact one_ne_zero (congrArg TrivSqZeroExt.snd (h hv))

/-- The actual translated relative map has its original native derivation coordinate. -/
theorem translated_coordinate :
    (translated -ᵥ reference : Derivation ℤ ↥S N.carrier) = derivative :=
  RelativeHom.derivation_vadd_vsub derivative reference

/-- Its vector difference on the indeterminate is the actual coefficient one. -/
theorem translated_difference_X :
    (translated -ᵥ reference : Derivation ℤ ↥S N.carrier) Polynomial.X = 1 := by
  rw [translated_coordinate, derivative_X]

/-- Including the vector difference gives the literal target kernel pair. -/
theorem translated_difference_inclusion :
    targetExtension.framingInclusion
      ((translated -ᵥ reference : Derivation ℤ ↥S N.carrier) Polynomial.X) =
        ((0, 1) : ↥targetExtension.E) := by
  simpa only [translated_difference_X] using
    (show targetExtension.framingInclusion (1 : N.carrier) =
      ((0, 1) : ↥targetExtension.E) from rfl)

/-- The actual target shift acting on relative maps. -/
def targetShift : targetExtension ⟶ targetExtension :=
  Hom.ofDerivation targetExtension derivative

/-- The actual negative target shift, which undoes a torsor translation. -/
def targetNegativeShift : targetExtension ⟶ targetExtension :=
  Hom.ofDerivation targetExtension (-derivative)

/-- The target shift retains its native polynomial coefficient formula. -/
@[simp]
theorem targetShift_apply (p m : Polynomial ℤ) :
    targetShift.hom.hom ((p, m) : ↥targetExtension.E) =
      ((p, m + derivative p) : ↥targetExtension.E) := by
  rw [Hom.ofDerivation_apply]
  change ((p, m) : TrivSqZeroExt (Polynomial ℤ) N.carrier) +
    TrivSqZeroExt.inr (derivative p) = (p, m + derivative p)
  apply TrivSqZeroExt.ext <;> simp

/-- Two target shifts are actual inverses of the corresponding negative shifts. -/
theorem targetShift_negative : targetShift ≫ targetNegativeShift = 𝟙 targetExtension :=
  Hom.ofDerivation_comp_neg targetExtension derivative

/-- The target shift itself is a nonidentity framed morphism over nonflat coefficients. -/
theorem targetShift_ne_identity : targetShift ≠ 𝟙 targetExtension := by
  intro h
  have hv := congrArg (fun f : targetExtension ⟶ targetExtension =>
    (f.hom.hom ((Polynomial.X, 0) : ↥targetExtension.E)).snd) h
  change (targetShift.hom.hom ((Polynomial.X, 0) : ↥targetExtension.E)).snd = 0 at hv
  rw [targetShift_apply, derivative_X, zero_add] at hv
  exact one_ne_zero hv

/-- A second actual target shift of the translated relative map. -/
def translatedTwice : RelativeHom zeroCoefficient sourceExtension targetExtension :=
  translated.comp (RelativeHom.ofHom targetShift)

/-- Two actual target shifts move the source indeterminate to coefficient two. -/
theorem translatedTwice_variable :
    translatedTwice.hom.hom ((Polynomial.X, 0) : ↥sourceExtension.E) =
      ((Polynomial.X, 2) : ↥targetExtension.E) := by
  change targetShift.hom.hom (translated.hom.hom ((Polynomial.X, 0) : ↥sourceExtension.E)) = _
  rw [translated_variable, targetShift_apply, derivative_X, one_add_one_eq_two]

/-- The second target shift adds the actual native relative-map derivation coordinate. -/
theorem translatedTwice_coordinate :
    (translatedTwice -ᵥ reference : Derivation ℤ ↥S N.carrier) = derivative + derivative := by
  change ((derivative +ᵥ (derivative +ᵥ reference)) -ᵥ reference :
    Derivation ℤ ↥S N.carrier) = derivative + derivative
  rw [← add_vadd, RelativeHom.derivation_vadd_vsub]

/-- The negative target shift recovers the actual reference relative map. -/
theorem translated_negative :
    translated.comp (RelativeHom.ofHom targetNegativeShift) = reference := by
  change (-derivative) +ᵥ (derivative +ᵥ reference) = reference
  rw [← add_vadd, neg_add_cancel, zero_vadd]

/-- The supplied real reference gives genuine coordinates for the noninvertible map. -/
theorem translated_reference_equivalence :
    RelativeHom.derivationEquivOf reference translated = derivative :=
  translated_coordinate

end MathlibExtTest.FramedMapDerivationTorsors
