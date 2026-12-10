/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomFramedNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomBaseNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.BaseHomIdentityComparison
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Nontriviality
public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModFour
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Actual mixed-base derivation maps into a nonsplit extension

The target is the published native nonsplit extension `ℤ/4 → ℤ/2`.
Base pullback along evaluation at zero from `ℤ[X]` has the coefficient module
annihilated by `X`, so this coefficient module is nonflat. Its actual first
projection is a noninjective reference map. The native polynomial derivation
with value one on `X` translates this reference, carrying the compatible pair
`(0,X)` to the nonzero kernel element two in the original target algebra.
The universal factors, coordinate differences and mixed-base composition laws
are exercised on these actual maps, with no algebra section of the target.
-/

@[expose] public noncomputable section

open CategoryTheory CommAlgCat CommAlgCat.FramedSquareZeroExtension
open scoped ModuleCat.Algebra

namespace MathlibExtTest.FramedBaseHomDerivationCoordinates

abbrev S₀ : CommAlgCat ℤ := SquareZeroZModFour.S
abbrev M₀ : ModuleCat ↥S₀ := SquareZeroZModFour.M
abbrev e₀ : FramedSquareZeroExtension S₀ M₀ := SquareZeroZModFour.nativeExtension
abbrev S₁ : CommAlgCat ℤ := CommAlgCat.of ℤ (Polynomial ℤ)

/-- Evaluation at zero with integer coefficients reduced modulo two is an actual base map. -/
def baseMap : S₁ ⟶ S₀ := CommAlgCat.ofHom (Polynomial.aeval (0 : ZMod 2))

abbrev R : ModuleCat ↥S₁ := (ModuleCat.restrictScalars baseMap.hom.toRingHom).obj M₀
abbrev e₁ : FramedSquareZeroExtension S₁ R := e₀.basePullback baseMap

/-- Use the actual native coefficient restriction for the integer action. -/
local instance coefficientIntModule : Module ℤ R.carrier :=
  ModuleCat.Algebra.instModuleCarrier (S₀ := ℤ) (S := ↥S₁) (M := R)

/-- Both the base and coefficient actions in the derivation tower are the actual stored actions. -/
local instance coefficientIntTower :
    @IsScalarTower ℤ ↥S₁ R.carrier S₁.algebra.toSMul R.isModule.toSMul
      coefficientIntModule.toSMul :=
  ModuleCat.Algebra.instIsScalarTowerCarrier (S₀ := ℤ) (S := ↥S₁) (M := R)

/-- The native ground-ring comparison supplies coefficient one in the restricted module. -/
local instance restrictedOne : OfNat R.carrier 1 where
  ofNat := basePullbackCoefficientKLinear (M := M₀) baseMap (1 : M₀.carrier)

/-- The coefficient one retains its actual residue-field value. -/
theorem restricted_one_value : (show M₀.carrier from (1 : R.carrier)) = (1 : M₀.carrier) := rfl

/-- The published target remains nonsplit, detected by its actual characteristic obstruction. -/
theorem target_class_nonzero : (Quotient.mk' e₀ : Exalcomm S₀ M₀) ≠ 0 :=
  exalcomm_mk_ne_zero_of_natCast S₀ M₀ e₀ 2
    (by change (2 : ZMod 2) = 0; exact ZMod.natCast_self 2)
    (by change (2 : ZMod 4) ≠ 0; exact SquareZeroZModFour.two_nonzero)

/-- There is no unital target algebra section of the residue projection. -/
theorem target_has_no_section : ¬ ∃ s : S₀ ⟶ e₀.E, s ≫ e₀.proj = 𝟙 S₀ := by
  rintro ⟨s, _⟩
  exact SquareZeroZModFour.no_unital_map ⟨s⟩

/-- Coefficient one is the nonzero kernel element two in the actual target algebra. -/
theorem target_framing_one : e₀.framingInclusion (1 : M₀.carrier) = (2 : ↥e₀.E) := by
  have ht : e₀.kerIso.symm (1 : M₀.carrier) = SquareZeroZModFour.two := by
    apply e₀.kerIso.injective
    rw [e₀.kerIso.apply_symm_apply, SquareZeroZModFour.nativeConstructor_frame_two]
  change (e₀.kerIso.symm (1 : M₀.carrier)).val = (2 : ZMod 4)
  exact congrArg Subtype.val ht

/-- The new indeterminate annihilates coefficient one in the actual restricted module. -/
theorem coefficient_X_one : (Polynomial.X : ↥S₁) • (1 : R.carrier) = 0 := by
  change Polynomial.aeval (0 : ZMod 2) Polynomial.X * (1 : ZMod 2) = 0
  simp

/-- The coefficient module in this source base change is nonflat. -/
theorem coefficient_not_flat : ¬ Module.Flat ↥S₁ R.carrier := by
  intro h
  let : Module.Flat ↥S₁ R.carrier := h
  have hx : IsRegular (Polynomial.X : ↥S₁) := IsRegular.of_ne_zero Polynomial.X_ne_zero
  have hz : (1 : R.carrier) = 0 := hx.smul_eq_zero_iff_right.mp coefficient_X_one
  let c := ModuleCat.restrictScalarsComp'App (algebraMap ℤ ↥S₁) baseMap.hom.toRingHom
    (algebraMap ℤ ↥S₀) (by
      apply RingHom.ext
      intro a
      exact (baseMap.hom.commutes a).symm) M₀
  have hi : Function.Injective (basePullbackCoefficientKLinear (M := M₀) baseMap) :=
    c.toLinearEquiv.injective
  have hm : (1 : M₀.carrier) = 0 := hi
    (hz.trans (map_zero (basePullbackCoefficientKLinear (M := M₀) baseMap)).symm)
  exact one_ne_zero hm

/-- The actual first-coordinate map is a base-relative extension map over the identity coefficients. -/
abbrev reference : BaseHom baseMap (𝟙 R) e₁ e₀ := e₀.basePullbackToOriginal baseMap

/-- A compatible pair with new base coordinate X and original target-algebra coordinate zero. -/
def «variable» : ↥e₁.E := e₀.basePullbackMk baseMap (0 : ↥e₀.E) Polynomial.X (by
  change (0 : ZMod 2) = Polynomial.aeval (0 : ZMod 2) Polynomial.X
  simp)

/-- The actual source projection retains the indeterminate. -/
theorem variable_proj : e₁.proj.hom «variable» = Polynomial.X := rfl

/-- The compatible pair is nonzero even though its original algebra coordinate is zero. -/
theorem variable_ne_zero : «variable» ≠ 0 := by
  intro h
  have hp := congrArg e₁.proj.hom h
  rw [variable_proj, map_zero] at hp
  exact Polynomial.X_ne_zero hp

/-- The reference map kills the nonzero compatible pair. -/
theorem reference_variable : reference.hom.hom «variable» = (0 : ↥e₀.E) := rfl

/-- The reference is not an invertible extending-algebra map; its actual function is noninjective. -/
theorem reference_not_injective : ¬ Function.Injective reference.hom.hom := by
  intro h
  have hv : reference.hom.hom «variable» = reference.hom.hom 0 :=
    reference_variable.trans (map_zero reference.hom.hom).symm
  exact variable_ne_zero (h hv)

/-- Native polynomial derivation with value one on X, in the nonflat restricted coefficient module. -/
def derivative : Derivation ℤ ↥S₁ R.carrier := Polynomial.mkDerivation ℤ (1 : R.carrier)

/-- The coefficient value on X is the actual restricted one. -/
@[simp]
theorem derivative_X : derivative Polynomial.X = (1 : R.carrier) :=
  Polynomial.mkDerivation_X (R := ℤ) (1 : R.carrier)

/-- Translate the noninjective reference through its actual paired factor. -/
def shift : BaseHom baseMap (𝟙 R) e₁ e₀ := derivative +ᵥ reference

/-- The original target-algebra image moves by the nonzero kernel element two. -/
theorem shift_variable : shift.hom.hom «variable» = (2 : ↥e₀.E) := by
  change (derivative +ᵥ reference).hom.hom «variable» = (2 : ↥e₀.E)
  rw [BaseHom.derivation_vadd_apply, reference_variable, variable_proj, derivative_X]
  change (0 : ↥e₀.E) + e₀.framingInclusion (1 : M₀.carrier) = (2 : ↥e₀.E)
  rw [target_framing_one, zero_add]

/-- The translation is a nonidentity change of actual base-relative extension maps. -/
theorem shift_ne_reference : shift ≠ reference := by
  intro h
  have hv := congrArg (fun r : BaseHom baseMap (𝟙 R) e₁ e₀ => r.hom.hom «variable») h
  rw [shift_variable, reference_variable] at hv
  exact SquareZeroZModFour.two_nonzero hv

local instance : Nonempty (BaseHom baseMap (𝟙 R) e₁ e₀) := ⟨reference⟩

/-- The supplied actual reference earns the native derivation torsor instance. -/
example : AddTorsor (Derivation ℤ ↥S₁ R.carrier) (BaseHom baseMap (𝟙 R) e₁ e₀) := inferInstance

/-- The native coordinate equivalence recovers the independently chosen polynomial derivation. -/
theorem shift_coordinate : BaseHom.derivationEquivOf reference shift = derivative :=
  BaseHom.derivation_vadd_vsub derivative reference

/-- Its affine version has exactly the same actual coordinate. -/
theorem shift_affine_coordinate : BaseHom.derivationAffineEquivOf reference shift = derivative :=
  BaseHom.derivation_vadd_vsub derivative reference

/-- The coordinate on the retained indeterminate is one in the actual restricted coefficient module. -/
theorem shift_coordinate_X : BaseHom.derivationEquivOf reference shift Polynomial.X =
    (1 : R.carrier) := (congrArg (fun d : Derivation ℤ ↥S₁ R.carrier => d Polynomial.X)
      shift_coordinate).trans derivative_X

/-- The ordinary framed universal factor retains both the moved algebra coordinate and new base X. -/
theorem shift_universal_variable :
    ((BaseHom.universalFramedHomEquiv baseMap (𝟙 R) e₁ e₀ shift).hom.hom
      ((e₁.pushoutRelativeHom (𝟙 R : R ⟶ R).hom).hom.hom «variable»)).val =
        ((2 : ↥e₀.E), Polynomial.X) :=
  (BaseHom.universalFramedHomEquiv_apply_val shift «variable»).trans
    (congrArg₂ Prod.mk shift_variable variable_proj)

/-- The concrete actual map proves equality of the two universal framed extension classes. -/
theorem reference_universal_class_eq :
    (Quotient.mk' (e₁.pushout (𝟙 R : R ⟶ R).hom) : Exalcomm S₁ R) =
      Quotient.mk' (e₀.basePullback baseMap) :=
  BaseHom.nonempty_iff_class_eq.mp ⟨reference⟩

/-- The coefficient module has characteristic two, so the native derivation has zero double. -/
theorem derivative_add_self : derivative + derivative = 0 := by
  apply Derivation.ext
  intro p
  change (show ZMod 2 from derivative p) + (show ZMod 2 from derivative p) = 0
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) _

/-- Two source-base translations of this actual nonsplit-target map recover the reference. -/
theorem translate_twice : derivative +ᵥ shift = reference := by
  change derivative +ᵥ (derivative +ᵥ reference) = reference
  rw [← add_vadd, derivative_add_self, zero_vadd]

/-- Lift the same native vector through the actual identity-base coefficient comparison. -/
abbrev identityDerivative : Derivation ℤ ↥S₁
    ((ModuleCat.restrictScalars (𝟙 S₁ : S₁ ⟶ S₁).hom.toRingHom).obj R).carrier :=
  (BaseHom.identityBaseDerivationEquiv R).symm derivative

abbrev sourceIdentity := BaseHom.id e₁
abbrev sourceShift := identityDerivative +ᵥ sourceIdentity

/-- The two mixed-base composition contributions have coefficient one on X. -/
theorem identityDerivative_X : (show R.carrier from identityDerivative Polynomial.X) =
    (1 : R.carrier) := by
  have h := congrArg (fun d : Derivation ℤ ↥S₁ R.carrier => d Polynomial.X)
    ((BaseHom.identityBaseDerivationEquiv R).apply_symm_apply derivative)
  exact h.trans derivative_X

/-- Actual mixed-base composition retains the sum of the two independently supplied derivations. -/
theorem mixed_composition_coordinate :
    (sourceShift.comp shift -ᵥ sourceIdentity.comp reference : Derivation ℤ ↥S₁
      ((ModuleCat.restrictScalars ((𝟙 S₁) ≫ baseMap).hom.toRingHom).obj M₀).carrier) =
        BaseHom.postcompDerivation (𝟙 S₁) baseMap (𝟙 R) identityDerivative +
          BaseHom.precompDerivation (𝟙 S₁) baseMap derivative := by
  have h := BaseHom.derivation_vadd_comp_derivation_vadd
    identityDerivative derivative sourceIdentity reference
  have hv := congrArg (fun r : BaseHom ((𝟙 S₁) ≫ baseMap)
      (BaseHom.compCoefficient (𝟙 S₁) baseMap (BaseHom.idCoefficient R) (𝟙 R)) e₁ e₀ =>
    (r -ᵥ sourceIdentity.comp reference : Derivation ℤ ↥S₁
      ((ModuleCat.restrictScalars ((𝟙 S₁) ≫ baseMap).hom.toRingHom).obj M₀).carrier)) h
  simpa only [BaseHom.derivation_vadd_vsub] using hv

/-- The actual two composition contributions cancel in the residue coefficient on X. -/
theorem mixed_composition_coordinate_X :
    (show M₀.carrier from
      (sourceShift.comp shift -ᵥ sourceIdentity.comp reference : Derivation ℤ ↥S₁
        ((ModuleCat.restrictScalars ((𝟙 S₁) ≫ baseMap).hom.toRingHom).obj M₀).carrier)
          Polynomial.X) = 0 := by
  rw [mixed_composition_coordinate]
  change (show M₀.carrier from identityDerivative Polynomial.X) +
    (show M₀.carrier from derivative Polynomial.X) = 0
  have hq : (show M₀.carrier from identityDerivative Polynomial.X) = (1 : M₀.carrier) :=
    (congrArg (fun m : R.carrier => (show M₀.carrier from m)) identityDerivative_X).trans
      restricted_one_value
  have hr : (show M₀.carrier from derivative Polynomial.X) = (1 : M₀.carrier) :=
    (congrArg (fun m : R.carrier => (show M₀.carrier from m)) derivative_X).trans
      restricted_one_value
  rw [hq, hr]
  decide

/-- Including the computed mixed-base vector gives the actual zero image of the compatible pair. -/
theorem mixed_composition_variable : (sourceShift.comp shift).hom.hom «variable» = 0 := by
  have h := BaseHom.framingInclusion_derivation_vsub
    (sourceShift.comp shift) (sourceIdentity.comp reference) «variable»
  have hz : e₀.framingInclusion (show M₀.carrier from
      (sourceShift.comp shift -ᵥ sourceIdentity.comp reference : Derivation ℤ ↥S₁
        ((ModuleCat.restrictScalars ((𝟙 S₁) ≫ baseMap).hom.toRingHom).obj M₀).carrier)
          (e₁.proj.hom «variable»)) = 0 := by
    rw [variable_proj, mixed_composition_coordinate_X, map_zero]
  have hbase : (sourceIdentity.comp reference).hom.hom «variable» = 0 := reference_variable
  have hv : (sourceShift.comp shift).hom.hom «variable» - 0 = 0 := by
    rw [hbase] at h
    exact h.symm.trans hz
  simpa only [sub_zero] using hv

end MathlibExtTest.FramedBaseHomDerivationCoordinates
