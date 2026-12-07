/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarHomologyEndomorphism
public import MathlibExt.Algebra.Homology.HomologyBialgebra.ProjectiveFlatHopf
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# Scalar-extension diagrams of earned homology Hopf operations

The actual projective-flat chain Hopf object constructs its native
graded homology Hopf object. The earned S-linear comparison then
gives scalar-extension diagrams on the actual extended homology.
All maps below retain the extended original graded tensor objects,
so that tensor scalar-distribution comparisons can be inserted by
callers without changing a chosen tensor model.

Multiplication, coproduct, unit, counit and antipode use the actual
constructed homology operations. Both convolution laws and all
bimonoid compatibility diagrams follow from those constructed native
laws. No output Hopf structure or output law is an input. Original
projective terms and flat native homology are the coefficient input;
the scalar ring homomorphism may be nonflat.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v w

namespace HomologicalComplex.HomologyBialgebra.ProjectiveFlat.ScalarDiagrams

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R
local notation "MS" => ModuleCat.{max u v w} S
local notation "GrR" => GradedObject ℕ MR
local notation "ChR" => ChainComplex MR ℕ
local notation "E" => ModuleCat.extendScalars.{u, v, max u v w}

local instance : HasFiniteBiproducts MR := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MR :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, max v w} (R := R)

/-- The actual source homology Hopf object is constructed by the received earned functor. -/
abbrev sourceHomology (A : HopfEligible.{u, max v w} R) : Hopf GrR :=
  (homologyHopfFunctor R).obj A

/-- Actual original term projectivity supplies the required flat terms. -/
theorem source_terms_flat (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    Module.Flat R (A.obj.X.X n) :=
  HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective A.obj.X A.property.1 n

/-- The actual extended complex, formed by native scalar extension. -/
abbrev extendedComplex (f : R →+* S) (A : HopfEligible.{u, max v w} R) :
    ChainComplex MS ℕ := (ScalarBaseChange.extension f).obj A.obj.X

/-- The actual S-linear native homology comparison; its inverse is earned. -/
def comparison (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (extendedComplex f A).homology n ≅ (E f).obj ((sourceHomology A).X n) :=
  ScalarBaseChange.scalarExtensionHomologyIso f A.obj.X
    (source_terms_flat A) A.property.2 n

/-- Scalar extension retains every actual projective source term. -/
theorem extended_terms_projective (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    Projective ((extendedComplex f A).X n) :=
  ScalarBaseChange.scalarExtension_terms_projective f A.obj.X A.property.1 n

/-- Flatness of the actual extended homology is earned over the target ring. -/
theorem extended_homology_flat (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    Module.Flat S ((extendedComplex f A).homology n) :=
  ScalarBaseChange.scalarExtension_homology_flat f A.obj.X
    (source_terms_flat A) A.property.2 n

/-- The multiplication diagram retains the actual original graded tensor object. -/
def mul (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (E f).obj (((sourceHomology A).X ⊗ (sourceHomology A).X) n) ⟶
      (extendedComplex f A).homology n :=
  (E f).map (MonObj.mul (X := (sourceHomology A).X) n) ≫ (comparison f A n).inv

/-- The unit diagram is an actual S-linear map through the earned comparison. -/
def one (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (E f).obj ((𝟙_ GrR) n) ⟶ (extendedComplex f A).homology n :=
  (E f).map (MonObj.one (X := (sourceHomology A).X) n) ≫ (comparison f A n).inv

/-- The coproduct diagram retains the actual original graded tensor object. -/
def comul (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (extendedComplex f A).homology n ⟶
      (E f).obj (((sourceHomology A).X ⊗ (sourceHomology A).X) n) :=
  (comparison f A n).hom ≫ (E f).map (ComonObj.comul (X := (sourceHomology A).X) n)

/-- The counit diagram retains the actual original graded tensor unit. -/
def counit (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (extendedComplex f A).homology n ⟶ (E f).obj ((𝟙_ GrR) n) :=
  (comparison f A n).hom ≫ (E f).map (ComonObj.counit (X := (sourceHomology A).X) n)

/-- The antipode is the actual homology map of the scalar-extended source chain antipode. -/
def antipode (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (extendedComplex f A).homology n ⟶ (extendedComplex f A).homology n :=
  homologyMap ((ScalarBaseChange.extension f).map (HopfObj.antipode (X := A.obj.X))) n

/-- The actual antipode commutes with the canonical S-linear comparison. -/
@[reassoc]
theorem antipode_comp_comparison (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    antipode f A n ≫ (comparison f A n).hom =
      (comparison f A n).hom ≫
        (E f).map (HopfObj.antipode (X := (sourceHomology A).X) n) := by
  rw [homologyHopfFunctor_obj_antipode]
  exact ScalarBaseChange.scalarExtensionHomologyIso_naturality f
    (source_terms_flat A) A.property.2 (source_terms_flat A) A.property.2
    (HopfObj.antipode (X := A.obj.X)) n

/-- The actual antipode is the comparison conjugate of the constructed original homology antipode. -/
theorem antipode_eq (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    antipode f A n = (comparison f A n).hom ≫
      (E f).map (HopfObj.antipode (X := (sourceHomology A).X) n) ≫ (comparison f A n).inv := by
  apply (cancel_mono (comparison f A n).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact antipode_comp_comparison f A n

/-- The actual unit-counit diagram is the scalar extension of the native identity. -/
theorem one_counit (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    one f A n ≫ counit f A n = 𝟙 _ := by
  have h := congrFun (BimonObj.one_counit (sourceHomology A).X) n
  simp only [one, counit, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h,
    Functor.map_id]

/-- The actual unit-coproduct diagram follows from the constructed bimonoid law. -/
theorem one_comul (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    one f A n ≫ comul f A n =
      (E f).map (((λ_ (𝟙_ GrR)).inv ≫
        (MonObj.one (X := (sourceHomology A).X) ⊗ₘ
          MonObj.one (X := (sourceHomology A).X))) n) := by
  have h := congrFun (Bimon.one_comul (sourceHomology A).X) n
  simp only [one, comul, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h]

/-- The actual multiplication-counit diagram follows from the constructed bimonoid law. -/
theorem mul_counit (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    mul f A n ≫ counit f A n =
      (E f).map (((ComonObj.counit (X := (sourceHomology A).X) ⊗ₘ
        ComonObj.counit (X := (sourceHomology A).X)) ≫ (λ_ (𝟙_ GrR)).hom) n) := by
  have h := congrFun (Bimon.mul_counit (sourceHomology A).X) n
  simp only [mul, counit, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h]

/-- Multiplication and coproduct retain the actual canonical Koszul interchange diagram. -/
theorem mul_comul (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    mul f A n ≫ comul f A n =
      (E f).map (((ComonObj.comul (X := (sourceHomology A).X) ⊗ₘ
        ComonObj.comul (X := (sourceHomology A).X)) ≫
        tensorμ (sourceHomology A).X (sourceHomology A).X
          (sourceHomology A).X (sourceHomology A).X ≫
        (MonObj.mul (X := (sourceHomology A).X) ⊗ₘ
          MonObj.mul (X := (sourceHomology A).X))) n) := by
  have h := congrFun (BimonObj.mul_comul (sourceHomology A).X) n
  simp only [mul, comul, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h]

/-- The actual counit-unit endomorphism on scalar-extended native homology. -/
def unitCounit (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (extendedComplex f A).homology n ⟶ (extendedComplex f A).homology n :=
  counit f A n ≫ one f A n

/-- The left convolution diagram is formed from the actual constructed homology operations. -/
def leftConvolution (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (extendedComplex f A).homology n ⟶ (extendedComplex f A).homology n :=
  (comparison f A n).hom ≫
    (E f).map ((ComonObj.comul (X := (sourceHomology A).X) ≫
      HopfObj.antipode (X := (sourceHomology A).X) ▷ (sourceHomology A).X ≫
      MonObj.mul (X := (sourceHomology A).X)) n) ≫ (comparison f A n).inv

/-- The right convolution diagram uses the same actual comparison and antipode. -/
def rightConvolution (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (extendedComplex f A).homology n ⟶ (extendedComplex f A).homology n :=
  (comparison f A n).hom ≫
    (E f).map ((ComonObj.comul (X := (sourceHomology A).X) ≫
      (sourceHomology A).X ◁ HopfObj.antipode (X := (sourceHomology A).X) ≫
      MonObj.mul (X := (sourceHomology A).X)) n) ≫ (comparison f A n).inv

/-- The left convolution identity follows from the constructed original native Hopf law. -/
theorem leftConvolution_eq_unitCounit (f : R →+* S)
    (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    leftConvolution f A n = unitCounit f A n := by
  have h := congrFun (HopfObj.antipode_left (sourceHomology A).X) n
  simp only [leftConvolution, unitCounit, counit, one, h, Functor.map_comp, Category.assoc]

/-- The right convolution identity follows from the same constructed native Hopf object. -/
theorem rightConvolution_eq_unitCounit (f : R →+* S)
    (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    rightConvolution f A n = unitCounit f A n := by
  have h := congrFun (HopfObj.antipode_right (sourceHomology A).X) n
  simp only [rightConvolution, unitCounit, counit, one, h, Functor.map_comp, Category.assoc]

/-- The counit-unit diagram is an actual idempotent endomorphism. -/
theorem unitCounit_idempotent (f : R →+* S)
    (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    unitCounit f A n ≫ unitCounit f A n = unitCounit f A n := by
  simp only [unitCounit, Category.assoc, one_counit, Category.id_comp]

/-- The coproduct diagram has the actual scalar-extended left-counit retraction. -/
def comulRetraction (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    (E f).obj (((sourceHomology A).X ⊗ (sourceHomology A).X) n) ⟶
      (extendedComplex f A).homology n :=
  (E f).map ((ComonObj.counit (X := (sourceHomology A).X) ▷
      (sourceHomology A).X ≫ (λ_ (sourceHomology A).X).hom) n) ≫
    (comparison f A n).inv

/-- The actual coproduct remains split monic under an arbitrary nonflat scalar map. -/
theorem comul_retraction (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    comul f A n ≫ comulRetraction f A n = 𝟙 _ := by
  have h : ComonObj.comul (X := (sourceHomology A).X) ≫
      ComonObj.counit (X := (sourceHomology A).X) ▷ (sourceHomology A).X ≫
      (λ_ (sourceHomology A).X).hom = 𝟙 _ := by
    simp only [ComonObj.counit_comul_assoc, Iso.inv_hom_id]
  have hn := congrFun h n
  simp only [comul, comulRetraction, Category.assoc, ← Functor.map_comp, hn,
    Functor.map_id, Category.id_comp, Iso.hom_inv_id]

/-- No nonzero actual homology class is lost under the constructed coproduct diagram. -/
theorem comul_injective (f : R →+* S) (A : HopfEligible.{u, max v w} R) (n : ℕ) :
    Function.Injective (comul f A n) := by
  have h := comul_retraction f A n
  intro x y hxy
  have q := congrArg (comulRetraction f A n) hxy
  have hx := congrArg (fun g => g x) h
  have hy := congrArg (fun g => g y) h
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply, hx, hy] using q

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat.ScalarDiagrams
