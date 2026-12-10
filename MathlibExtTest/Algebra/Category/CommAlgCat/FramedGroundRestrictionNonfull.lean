/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Composition
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Torsors
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Rigidity
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Nontriviality
public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModFour
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A faithful, nonfull ground restriction of a nonsplit extension

Pull back the actual extension ℤ/4 → ℤ/2 along evaluation at zero from
(ℤ/2)[X]. This pulled extension itself is nonsplit: its base has
characteristic two, while its extending ring has a nonzero element two.
Its coefficient module is the residue field with X acting by zero, hence
is nonflat. The compatible pair (0,X) is an actual nonzero element.

Regard this extension over its own extending ring, where native derivations
and actual framed automorphisms are rigid. Restrict to ℤ. The native
polynomial derivation now gives an actual automorphism carrying (0,X) to
(2,X). Its derivation fails the original extending-ground kernel condition,
so the automorphism has no original lift. The actual restriction functor
is faithful and not full. No algebra section or expected-map premise is used.
-/

@[expose] public noncomputable section

open CategoryTheory CommAlgCat CommAlgCat.FramedSquareZeroExtension
open scoped ModuleCat.Algebra CommAlgCat.FramedGroundScalars

namespace MathlibExtTest.FramedGroundRestrictionNonfull

abbrev C := ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev S₀ : CommAlgCat ℤ := SquareZeroZModFour.S
abbrev M₀ : ModuleCat ↥S₀ := SquareZeroZModFour.M
abbrev e₀ : FramedSquareZeroExtension S₀ M₀ := SquareZeroZModFour.nativeExtension
abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (Polynomial C)

/-- Evaluation at zero is an actual integer-algebra map to the residue base. -/
def evaluation : S ⟶ S₀ := CommAlgCat.ofHom
  { toRingHom := Polynomial.evalRingHom (0 : C)
    commutes' := by
      intro z
      change (Polynomial.evalRingHom (0 : C)) (z : Polynomial C) = (z : C)
      exact map_intCast _ z }

abbrev N : ModuleCat ↥S := (ModuleCat.restrictScalars evaluation.hom.toRingHom).obj M₀
abbrev e : FramedSquareZeroExtension S N := e₀.basePullback evaluation
abbrev G : CommAlgCat ↥e.E := e.extendingGroundBase
abbrev rigid : FramedSquareZeroExtension G N := e.overExtendingAlgebra
abbrev restrictedBase : CommAlgCat ℤ :=
  (CommAlgCat.restrictScalars (algebraMap ℤ ↥e.E)).obj G
abbrev restricted : FramedSquareZeroExtension restrictedBase N :=
  rigid.restrictGround (algebraMap ℤ ↥e.E)

/-- Keep the actual algebra action stored by the composite restriction. -/
local instance actualIntegerAlgebra : Algebra ℤ ↥restrictedBase := restrictedBase.algebra

/-- Keep the actual coefficient action through the composite restricted base. -/
local instance actualIntegerModule : Module ℤ N.carrier :=
  Module.compHom N.carrier (algebraMap ℤ ↥restrictedBase)

/-- The actual base and coefficient actions retain the native integer scalar tower. -/
local instance actualIntegerTower :
    @IsScalarTower ℤ ↥restrictedBase N.carrier actualIntegerAlgebra.toSMul N.isModule.toSMul
      actualIntegerModule.toSMul :=
  ModuleCat.Algebra.instIsScalarTowerCarrier (S₀ := ℤ) (S := ↥restrictedBase) (M := N)

/-- The polynomial coefficient algebra is the native polynomial structural algebra. -/
local instance coefficientAlgebra : Algebra C ↥restrictedBase :=
  inferInstanceAs (Algebra C (Polynomial C))

/-- Restrict the actual base-module action through the native polynomial coefficient map. -/
local instance coefficientModule : Module C N.carrier :=
  Module.compHom N.carrier (algebraMap C ↥restrictedBase)

/-- This coefficient action and the actual base-module action form their composite tower. -/
local instance coefficientTower :
    @IsScalarTower C ↥restrictedBase N.carrier coefficientAlgebra.toSMul N.isModule.toSMul
      coefficientModule.toSMul :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- Integer structural maps agree through the polynomial coefficient ring, even for the
actual composite restricted algebra action. -/
local instance integerCoefficientBaseTower : IsScalarTower ℤ C ↥restrictedBase :=
  IsScalarTower.of_algebraMap_eq fun z => by
    have hi : algebraMap ℤ ↥restrictedBase z = (z : ↥restrictedBase) := by
      simpa using (map_intCast (algebraMap ℤ ↥restrictedBase) z)
    have hc : algebraMap C ↥restrictedBase (algebraMap ℤ C z) = (z : ↥restrictedBase) := by
      simpa using (map_intCast ((algebraMap C ↥restrictedBase).comp (algebraMap ℤ C)) z)
    exact hi.trans hc.symm

/-- The actual integer coefficient module is compatible with this genuine coefficient tower. -/
local instance integerCoefficientModuleTower : IsScalarTower ℤ C N.carrier :=
  IsScalarTower.of_algebraMap_smul fun z m => by
    change algebraMap C ↥restrictedBase (algebraMap ℤ C z) • m =
      algebraMap ℤ ↥restrictedBase z • m
    exact congrArg (fun s : ↥restrictedBase => s • m)
      (IsScalarTower.algebraMap_apply ℤ C ↥restrictedBase z).symm

/-- A named coefficient avoids introducing a second integer-module dictionary. -/
def oneCoefficient : N.carrier := (show M₀.carrier from (1 : C))

/-- The retained residue coefficient is nonzero. -/
theorem oneCoefficient_ne_zero : oneCoefficient ≠ 0 := by
  change (1 : C) ≠ 0
  exact one_ne_zero

/-- The actual source base has characteristic two. -/
theorem source_two_zero : (2 : ↥S) = 0 := by
  calc
    (2 : Polynomial C) = Polynomial.C (2 : C) := (map_natCast Polynomial.C 2).symm
    _ = 0 := by rw [ZMod.natCast_self 2, map_zero]

/-- The pulled extending ring still has a nonzero element two. -/
theorem extension_two_nonzero : (2 : ↥e.E) ≠ 0 := by
  intro h
  have hf := congrArg (e₀.basePullbackFst evaluation).hom h
  have ht : (e₀.basePullbackFst evaluation).hom (2 : ↥e.E) = (2 : ZMod 4) :=
    map_natCast _ 2
  have hz : (e₀.basePullbackFst evaluation).hom (0 : ↥e.E) = (0 : ZMod 4) := map_zero _
  exact SquareZeroZModFour.two_nonzero (ht.symm.trans (hf.trans hz))

/-- This pulled extension has no unital algebra section of its own projection. -/
theorem source_has_no_section : ¬ ∃ s : S ⟶ e.E, s ≫ e.proj = 𝟙 S := by
  rintro ⟨s, _⟩
  have hs := congrArg s.hom source_two_zero
  have ht : s.hom (2 : ↥S) = (2 : ↥e.E) := map_natCast _ 2
  have hz : s.hom (0 : ↥S) = (0 : ↥e.E) := map_zero _
  exact extension_two_nonzero (ht.symm.trans (hs.trans hz))

/-- Its actual framed extension class is nonzero, rather than merely its target's class. -/
theorem source_class_nonzero : (Quotient.mk' e : Exalcomm S N) ≠ 0 :=
  exalcomm_mk_ne_zero_of_natCast S N e 2 source_two_zero extension_two_nonzero

/-- X annihilates the retained nonzero residue coefficient in the actual source module. -/
theorem coefficient_X_one : (Polynomial.X : ↥S) • oneCoefficient = 0 := by
  change (Polynomial.evalRingHom (0 : C)) Polynomial.X * (1 : C) = 0
  simp

/-- The source coefficient module is nonflat, independently of either ground action. -/
theorem coefficient_not_flat : ¬ Module.Flat ↥S N.carrier := by
  intro h
  letI := h
  have hx : IsRegular (Polynomial.X : ↥S) := IsRegular.of_ne_zero Polynomial.X_ne_zero
  exact oneCoefficient_ne_zero (hx.smul_eq_zero_iff_right.mp coefficient_X_one)

/-- The original target framing sends coefficient one to the actual element two. -/
theorem target_frame_one : e₀.framingInclusion (1 : M₀.carrier) = (2 : ZMod 4) := by
  have ht : e₀.kerIso.symm (1 : M₀.carrier) = SquareZeroZModFour.two := by
    apply e₀.kerIso.injective
    rw [e₀.kerIso.apply_symm_apply, SquareZeroZModFour.nativeConstructor_frame_two]
  exact congrArg Subtype.val ht

/-- The actual compatible pair with source-base coordinate X. -/
def xLift : ↥e.E := e₀.basePullbackMk evaluation (0 : ZMod 4) Polynomial.X (by
  change (0 : C) = (Polynomial.evalRingHom (0 : C)) Polynomial.X
  simp)

/-- The actual original projection keeps the indeterminate. -/
@[simp]
theorem xLift_proj : e.proj.hom xLift = Polynomial.X := rfl

/-- The actual smaller-ground projection keeps the same indeterminate. -/
@[simp]
theorem restricted_xLift_proj : restricted.proj.hom xLift = Polynomial.X := rfl

/-- The compatible pair is nonzero in the actual nonsplit extending ring. -/
theorem xLift_ne_zero : xLift ≠ 0 := by
  intro h
  have hp := congrArg e.proj.hom h
  rw [xLift_proj, map_zero] at hp
  exact Polynomial.X_ne_zero hp

/-- Native polynomial derivation at coefficient one in the actual residue module. -/
def coefficientDerivative : Derivation C ↥restrictedBase N.carrier :=
  Polynomial.mkDerivation C oneCoefficient

/-- The actual integer derivation is Mathlib's native ground restriction. -/
def derivative : Derivation ℤ ↥restrictedBase N.carrier :=
  coefficientDerivative.restrictScalars ℤ

/-- Its value on X is the retained nonzero residue coefficient. -/
@[simp]
theorem derivative_X : derivative Polynomial.X = oneCoefficient :=
  Polynomial.mkDerivation_X (R := C) oneCoefficient

/-- The actual native smaller-ground derivation is nonzero. -/
theorem derivative_ne_zero : derivative ≠ 0 := by
  intro h
  have hx := Derivation.congr_fun h Polynomial.X
  rw [derivative_X] at hx
  exact oneCoefficient_ne_zero hx

/-- The actual extending-ground derivation space is rigid. -/
theorem extendingGround_derivation_rigid
    (d : Derivation ↥e.E ↥G N.carrier) : d = 0 := e.extendingGroundDerivation_eq_zero d

/-- Every actual native extending-ground automorphism is one. -/
theorem extendingGround_aut_rigid (a : CategoryTheory.Aut rigid) : a = 1 :=
  e.overExtendingAlgebra_aut_eq_one a

/-- The retained native derivation fails precisely the extending-ground precomposition kernel. -/
theorem derivative_not_groundKernel :
    derivative ∉ groundDerivationKernel (R := ℤ) (S := G) (M := N) := by
  intro hd
  have hx := (mem_groundDerivationKernel derivative).mp hd xLift
  change derivative (e.proj.hom xLift) = 0 at hx
  rw [xLift_proj, derivative_X] at hx
  exact oneCoefficient_ne_zero hx

/-- This actual integer derivation cannot be the restriction of an extending-ground derivation. -/
theorem derivative_has_no_ground_lift :
    ¬ ∃ d : Derivation ↥e.E ↥G N.carrier, restrictGroundDerivation (R := ℤ) d = derivative := by
  rintro ⟨d, hd⟩
  have hm := (restrictGroundDerivationEquiv (R := ℤ) (S := G) (M := N) d).property
  change restrictGroundDerivation (R := ℤ) d ∈ groundDerivationKernel (R := ℤ) (S := G) (M := N) at hm
  rw [hd] at hm
  exact derivative_not_groundKernel hm

/-- The actual native integer-ground automorphism generated by the independently chosen derivation. -/
def moved : CategoryTheory.Aut restricted := Aut.ofDerivation restricted derivative

/-- Its actual native derivation is the independently chosen polynomial derivation. -/
@[simp]
theorem moved_derivation :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation moved = derivative :=
  Aut.toDerivation_ofDerivation restricted derivative

/-- The actual retained framing element has the original kernel pair (2,0). -/
theorem restricted_frame_one_coordinates :
    (restricted.framingInclusion oneCoefficient).val = ((2 : ZMod 4), (0 : Polynomial C)) := by
  change (e.kerIso.symm oneCoefficient).val.val = ((2 : ZMod 4), (0 : Polynomial C))
  rw [basePullback_kerIso_symm_val]
  change (e₀.framingInclusion (1 : M₀.carrier), (0 : Polynomial C)) = (2, 0)
  rw [target_frame_one]

/-- The actual automorphism moves the compatible pair (0,X) to (2,X). -/
theorem moved_xLift_coordinates :
    (moved.asIso.hom.hom.hom xLift).val = ((2 : ZMod 4), (Polynomial.X : Polynomial C)) := by
  change ((Hom.ofDerivation restricted derivative).hom.hom xLift).val = _
  rw [Hom.ofDerivation_apply, restricted_xLift_proj, derivative_X]
  change (xLift.val.1 + (restricted.framingInclusion oneCoefficient).val.1,
    xLift.val.2 + (restricted.framingInclusion oneCoefficient).val.2) = (2, Polynomial.X)
  rw [show xLift.val.1 = (0 : ZMod 4) from rfl,
    show xLift.val.2 = (Polynomial.X : Polynomial C) from rfl,
    congrArg Prod.fst restricted_frame_one_coordinates,
    congrArg Prod.snd restricted_frame_one_coordinates, zero_add, add_zero]

/-- This is a nonidentity actual framed automorphism, witnessed on the retained compatible pair. -/
theorem moved_hom_ne_id : moved.asIso.hom ≠ 𝟙 restricted := by
  intro h
  have hv := congrArg (fun j : restricted ⟶ restricted => (j.hom.hom xLift).val.1) h
  rw [congrArg Prod.fst moved_xLift_coordinates] at hv
  change (2 : ZMod 4) = 0 at hv
  exact SquareZeroZModFour.two_nonzero hv

/-- Its actual reference difference is the original independently chosen derivation. -/
theorem moved_reference_coordinate :
    Hom.derivationEquivOf (𝟙 restricted) moved.asIso.hom = derivative := by
  have ht : derivative +ᵥ (𝟙 restricted) = moved.asIso.hom := by
    change (𝟙 restricted) ≫ Hom.ofDerivation restricted derivative = moved.asIso.hom
    rw [Category.id_comp] <;> rfl
  rw [← ht]
  exact Hom.derivation_vadd_vsub derivative (𝟙 restricted)

/-- The actual integer-ground framed map has no extending-ground lift. -/
theorem moved_hom_has_no_ground_lift :
    ¬ ∃ h : rigid ⟶ rigid, h.restrictGround (algebraMap ℤ ↥e.E) = moved.asIso.hom := by
  intro h
  exact moved_hom_ne_id ((e.exists_extendingGround_end_restriction_iff
    (algebraMap ℤ ↥e.E) moved.asIso.hom).mp h)

/-- The actual native automorphism has no extending-ground lift, by the native kernel criterion. -/
theorem moved_aut_has_no_ground_lift :
    ¬ ∃ a : CategoryTheory.Aut rigid, Aut.restrictGroundMap (R := ℤ) rigid a = moved := by
  intro h
  have hv := (Aut.exists_restrictGroundMap_eq_iff (R := ℤ) rigid moved).mp h xLift
  rw [moved_derivation] at hv
  change derivative (e.proj.hom xLift) = 0 at hv
  rw [xLift_proj, derivative_X] at hv
  exact oneCoefficient_ne_zero hv

/-- The actual smaller-ground restriction functor is faithful. -/
example : (restrictGroundFunctor (algebraMap ℤ ↥e.E) G N).Faithful := inferInstance

/-- It is not full on these actual nonsplit framed extensions. -/
theorem groundRestriction_not_full :
    ¬ (restrictGroundFunctor (algebraMap ℤ ↥e.E) G N).Full :=
  e.extendingGroundRestriction_not_full_of_end (algebraMap ℤ ↥e.E)
    moved.asIso.hom moved_hom_ne_id

end MathlibExtTest.FramedGroundRestrictionNonfull
