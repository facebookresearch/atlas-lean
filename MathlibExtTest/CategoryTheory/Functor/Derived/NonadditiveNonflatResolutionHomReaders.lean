/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomReaderValues
public import MathlibExtTest.CategoryTheory.Abelian.Injective.NonflatZModThreeReaders
import Mathlib.Tactic

/-!
# Actual ordinary Hom classes for a nonadditive nonflat constant coefficient

The actual integer module Q = ZMod 3 is nonflat. The constant coefficient
functor with value Q is nonadditive on any nonempty preadditive source. It
nevertheless inverts every arrow and hence is derived by any supplied actual
right-derivability structure.

At an actual adapted replacement and arbitrary actual localization, the
native HomCongr reader gives ordinary derived classes of the identity and
doubling endomorphisms of Q. Their inverse-coordinate values are one and two,
so both classes are nonzero and they are distinct. The actual native derived
doubling coefficient is consequently nonzero and not the identity.

All resolution and localization maps are the supplied actual maps. No
expected derived Iso, identity localization, zero group, additive coefficient
or global replacement factory is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe uA vA uC vC uD vD

namespace MathlibExtTest.NonadditiveResolutionHomReaders

abbrev H := ModuleCat.{0} ℤ
abbrev Q : H := NonflatZModThreeReaders.Q

/-- **The fixed actual coefficient is nonflat.**

**Hypotheses.** Q is the integer module ZMod 3. The closed concrete
regular-scalar witness proves Q is not flat as an integer module.

Source: derived here. -/
theorem coefficient_module_not_flat : ¬ Module.Flat ℤ (ZMod 3) :=
  NonflatZModThreeReaders.coefficient_not_flat

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}

/-- **The actual constant, nonadditive coefficient.**

**Hypotheses.** C is any category with independent object and morphism
universes. The coefficient C → ModuleCat(ℤ) has actual value Q = ZMod 3.

Source: derived here. -/
def coefficient (C : Type uC) [Category.{vC} C] : C ⥤ H :=
  (Functor.const C).obj Q

/-- **The constant coefficient is not additive on a nonempty preadditive source.**

**Hypotheses.** C is preadditive and X an actual object. The zero endomorphism
of X is sent to the nonzero identity of Q. This contradicts functor additivity.

Source: derived here. -/
theorem coefficient_not_additive [Preadditive C] (X : C) :
    ¬ (coefficient C).Additive := by
  intro h
  letI : (coefficient C).Additive := h
  have hz : (coefficient C).map (0 : X ⟶ X) = 0 := by simp
  change (𝟙 Q : Q ⟶ Q) = 0 at hz
  have hv : (1 : ZMod 3) = 0 := congrArg (fun f : Q ⟶ Q => f.hom 1) hz
  exact (by decide : (1 : ZMod 3) ≠ 0) hv

variable (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (L : C ⥤ D) [L.IsLocalization W₂]

private theorem coefficient_derives : Φ.Derives (coefficient C) := by
  intro X Y f hf
  change IsIso (𝟙 Q)
  infer_instance

/-- **The native derived coefficient existence is earned from the supplied structure.**

**Hypotheses.** Φ is an actual right-derivability structure for W₁,W₂.
The constant coefficient inverts every source arrow, so the native pointwise
and total right-derived existence theorems apply. No comparison Iso is input.

Source: derived here. -/
theorem coefficient_hasRightDerived : (coefficient C).HasRightDerivedFunctor W₂ := by
  letI : (coefficient C).HasPointwiseRightDerivedFunctor W₂ :=
    (coefficient_derives Φ).hasPointwiseRightDerivedFunctor
  exact (coefficient C).hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂

variable [(coefficient C).HasRightDerivedFunctor W₂]

/-- **The native ordinary Hom class of an actual coefficient endomorphism.**

**Hypotheses.** Use actual Φ,L above, an actual u : K → Φ(X) in W₂, and
f : Q → Q. HomCongr(id_Q,asIso d_u) gives f's class Q → RT(L(K)).
The comparison Iso is earned from the constant coefficient's derivability.

Source: derived here. -/
def scalarClass (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (f : Q ⟶ Q) : Q ⟶ ((coefficient C).totalRightDerived L W₂).obj (L.obj K) := by
  letI : IsIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability
      Φ (coefficient C) L (coefficient_derives Φ) X u hu
  exact (Iso.refl Q).homCongr
    (asIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu)) f

/-- **The inverse ordinary reader retains the actual original coordinates.**

**Hypotheses.** Use the supplied actual Φ,L,X,u above and an actual
g : Q → RT(L(K)). The native inverse HomCongr reader gives a morphism Q → Q.

Source: derived here. -/
def scalarRead (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (g : Q ⟶ ((coefficient C).totalRightDerived L W₂).obj (L.obj K)) : Q ⟶ Q := by
  letI : IsIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability
      Φ (coefficient C) L (coefficient_derives Φ) X u hu
  exact ((Iso.refl Q).homCongr
    (asIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu))).symm g

theorem scalarRead_scalarClass
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) (f : Q ⟶ Q) :
    scalarRead Φ L X u hu (scalarClass Φ L X u hu f) = f := by
  letI : IsIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability
      Φ (coefficient C) L (coefficient_derives Φ) X u hu
  exact Equiv.symm_apply_apply
    ((Iso.refl Q).homCongr
      (asIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu))) f

private theorem scalarRead_zero
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    scalarRead Φ L X u hu 0 = 0 := by
  letI : IsIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability
      Φ (coefficient C) L (coefficient_derives Φ) X u hu
  change ((Iso.refl Q).homCongr
    (asIso (totalRightDerivedResolutionComparison (coefficient C) L W₂ u hu))).symm 0 = _
  rw [totalRightDerivedResolutionHomReader_symm_apply
    Φ (coefficient C) L (coefficient_derives Φ) X u hu, zero_comp]

/-- **The actual identity and doubling classes have inverse-coordinate values one and two.**

**Hypotheses.** Use any actual adapted u and actual localization L above.
The native inverse reader evaluates the identity class at one as one and the
doubling class at one as two in ZMod 3, without additive coefficient assumptions.

Source: derived here. -/
theorem scalarClass_identity_value
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    (scalarRead Φ L X u hu (scalarClass Φ L X u hu (𝟙 Q))).hom 1 = 1 := by
  rw [scalarRead_scalarClass]
  rfl

theorem scalarClass_two_value
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    (scalarRead Φ L X u hu
      (scalarClass Φ L X u hu NonflatZModThreeReaders.twice)).hom 1 = 2 := by
  rw [scalarRead_scalarClass]
  exact NonflatZModThreeReaders.twice_one

theorem scalarClass_identity_ne_zero
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    scalarClass Φ L X u hu (𝟙 Q) ≠ 0 := by
  intro h
  have hv := congrArg (fun g => (scalarRead Φ L X u hu g).hom 1) h
  rw [scalarClass_identity_value, scalarRead_zero] at hv
  exact (by decide : (1 : ZMod 3) ≠ 0) hv

theorem scalarClass_two_ne_zero
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    scalarClass Φ L X u hu NonflatZModThreeReaders.twice ≠ 0 := by
  intro h
  have hv := congrArg (fun g => (scalarRead Φ L X u hu g).hom 1) h
  rw [scalarClass_two_value, scalarRead_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 0) hv

theorem scalarClass_two_ne_identity
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    scalarClass Φ L X u hu NonflatZModThreeReaders.twice ≠ scalarClass Φ L X u hu (𝟙 Q) := by
  intro h
  have hv := congrArg (fun g => (scalarRead Φ L X u hu g).hom 1) h
  rw [scalarClass_two_value, scalarClass_identity_value] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

/-- **The actual nonidentity doubling coefficient on the constant functor.**

**Hypotheses.** C is arbitrary and the constant coefficient has value Q.
The natural transformation has the actual doubling endomorphism at every
source object. Naturality uses identity maps, not additivity of the functor.

Source: derived here. -/
def doubleCoefficient : coefficient C ⟶ coefficient C where
  app _ := NonflatZModThreeReaders.twice
  naturality {_ _} f := by simp [coefficient]

/-- **The actual native derived doubling coefficient gives the doubling class.**

**Hypotheses.** Use actual Φ,L,X,u above. Let δ₂ be the native derived
transformation of doubleCoefficient. The identity class followed by δ₂,L(K)
is the actual doubling class. The inverse-coordinate value is two.

Source: derived here. -/
theorem scalarClass_doubleCoefficient
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    let δ₂ := rightDerivedNatTrans ((coefficient C).totalRightDerived L W₂)
      ((coefficient C).totalRightDerived L W₂)
      ((coefficient C).totalRightDerivedUnit L W₂)
      ((coefficient C).totalRightDerivedUnit L W₂) W₂ (doubleCoefficient (C := C))
    scalarClass Φ L X u hu NonflatZModThreeReaders.twice =
      scalarClass Φ L X u hu (𝟙 Q) ≫ δ₂.app (L.obj K) := by
  simpa only [scalarClass, doubleCoefficient, Category.id_comp] using
    totalRightDerivedResolutionHomReader_coefficient
      Φ (coefficient C) L (coefficient_derives Φ) (coefficient C) (coefficient_derives Φ)
      (doubleCoefficient (C := C)) X u hu Q (𝟙 Q)

theorem derivedDouble_ne_zero
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    let δ₂ := rightDerivedNatTrans ((coefficient C).totalRightDerived L W₂)
      ((coefficient C).totalRightDerived L W₂)
      ((coefficient C).totalRightDerivedUnit L W₂)
      ((coefficient C).totalRightDerivedUnit L W₂) W₂ (doubleCoefficient (C := C))
    δ₂.app (L.obj K) ≠ 0 := by
  intro h
  have he := scalarClass_doubleCoefficient Φ L X u hu
  rw [h, comp_zero] at he
  exact scalarClass_two_ne_zero Φ L X u hu he

theorem derivedDouble_ne_identity
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    let δ₂ := rightDerivedNatTrans ((coefficient C).totalRightDerived L W₂)
      ((coefficient C).totalRightDerived L W₂)
      ((coefficient C).totalRightDerivedUnit L W₂)
      ((coefficient C).totalRightDerivedUnit L W₂) W₂ (doubleCoefficient (C := C))
    δ₂.app (L.obj K) ≠ 𝟙 _ := by
  intro h
  have he := scalarClass_doubleCoefficient Φ L X u hu
  rw [h, Category.comp_id] at he
  exact scalarClass_two_ne_identity Φ L X u hu he

end MathlibExtTest.NonadditiveResolutionHomReaders
