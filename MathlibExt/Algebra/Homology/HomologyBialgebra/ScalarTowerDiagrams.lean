/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarHomologyMapComposition
public import MathlibExt.Algebra.Homology.HomologyBialgebra.ScalarHomologyNaturality

/-!
# Two-step scalar-extension Hopf diagrams

Successive scalar extension carries the actual original homology
Hopf operations to actual T-linear diagrams. The intermediate and
final term projectivity and homology flatness are earned. An
intermediate output Hopf object or output law is not supplied.

Balanced scalar cancellation identifies direct and successive
multiplication, unit, coproduct, counit, antipode and convolution
diagrams. Original scalar and carrier universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v w x

namespace HomologicalComplex.HomologyBialgebra.ProjectiveFlat.TowerDiagrams

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]
local notation "MR" => ModuleCat.{max u v w x} R
local notation "MT" => ModuleCat.{max u v w x} T
local notation "GrR" => GradedObject ℕ MR
local notation "E" => ModuleCat.extendScalars

local instance : HasFiniteBiproducts MR := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MR :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, max v w x} (R := R)

variable (f : R →+* S) (g : S →+* T)

/-- The actual complex obtained by both native scalar extensions. -/
abbrev extendedComplex (A : HopfEligible.{u, max v w x} R) :
    ChainComplex MT ℕ :=
  (ScalarBaseChange.extension g).obj ((ScalarBaseChange.extension f).obj A.obj.X)

/-- The actual successive comparison of native homology; both inverses are earned. -/
def comparison (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (extendedComplex f g A).homology n ≅
      (E g).obj ((E f).obj ((ScalarDiagrams.sourceHomology A).X n)) :=
  ScalarBaseChange.successiveHomologyComparisonIso f g A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 n

/-- Both actual scalar extensions retain the original term projectivity. -/
theorem terms_projective (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    Projective ((extendedComplex f g A).X n) :=
  ScalarBaseChange.scalarExtension_terms_projective g
    ((ScalarBaseChange.extension f).obj A.obj.X)
    (ScalarBaseChange.scalarExtension_terms_projective f A.obj.X A.property.1) n

/-- The actual final native homology is flat over the final scalar ring. -/
theorem homology_flat (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    Module.Flat T ((extendedComplex f g A).homology n) :=
  ScalarBaseChange.scalarExtension_homology_flat g
    ((ScalarBaseChange.extension f).obj A.obj.X)
    (ScalarBaseChange.intermediate_terms_flat f A.obj.X (ScalarDiagrams.source_terms_flat A))
    (ScalarBaseChange.intermediate_homology_flat f A.obj.X
      (ScalarDiagrams.source_terms_flat A) A.property.2) n

/-- The actual balanced homology map from direct to successive scalar extension. -/
abbrev directComparison (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (ScalarDiagrams.extendedComplex (g.comp f) A).homology n ⟶
      (extendedComplex f g A).homology n :=
  homologyMap (ScalarBaseChange.extensionCompComplexIso f g A.obj.X).hom n

/-- Direct and successive actual homology comparisons have the same scalar value. -/
@[reassoc]
theorem comparison_direct (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    directComparison f g A n ≫ (comparison f g A n).hom =
      (ScalarDiagrams.comparison (g.comp f) A n).hom ≫
        (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app
          ((ScalarDiagrams.sourceHomology A).X n) :=
  ScalarBaseChange.successiveHomologyComparisonIso_comp f g A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 n

/-- Successive multiplication uses the actual twice-extended original graded tensor object. -/
def mul (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (E g).obj ((E f).obj
        (((ScalarDiagrams.sourceHomology A).X ⊗ (ScalarDiagrams.sourceHomology A).X) n)) ⟶
      (extendedComplex f g A).homology n :=
  (E g).map ((E f).map (MonObj.mul (X := (ScalarDiagrams.sourceHomology A).X) n)) ≫
    (comparison f g A n).inv

/-- Successive unit is an actual T-linear diagram, with its native original graded unit. -/
def one (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (E g).obj ((E f).obj ((𝟙_ GrR) n)) ⟶ (extendedComplex f g A).homology n :=
  (E g).map ((E f).map (MonObj.one (X := (ScalarDiagrams.sourceHomology A).X) n)) ≫
    (comparison f g A n).inv

/-- Successive coproduct retains the actual twice-extended original graded tensor object. -/
def comul (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (extendedComplex f g A).homology n ⟶
      (E g).obj ((E f).obj
        (((ScalarDiagrams.sourceHomology A).X ⊗ (ScalarDiagrams.sourceHomology A).X) n)) :=
  (comparison f g A n).hom ≫
    (E g).map ((E f).map (ComonObj.comul (X := (ScalarDiagrams.sourceHomology A).X) n))

/-- Successive counit is the actual twice-extended counit followed by the earned comparison. -/
def counit (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (extendedComplex f g A).homology n ⟶ (E g).obj ((E f).obj ((𝟙_ GrR) n)) :=
  (comparison f g A n).hom ≫
    (E g).map ((E f).map (ComonObj.counit (X := (ScalarDiagrams.sourceHomology A).X) n))

/-- The successive antipode is the actual native homology map of the twice-extended chain antipode. -/
def antipode (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (extendedComplex f g A).homology n ⟶ (extendedComplex f g A).homology n :=
  homologyMap ((ScalarBaseChange.extension g).map
    ((ScalarBaseChange.extension f).map (HopfObj.antipode (X := A.obj.X)))) n

/-- The actual antipode is the successive comparison conjugate of the original constructed antipode. -/
theorem antipode_eq (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    antipode f g A n = (comparison f g A n).hom ≫
      (E g).map ((E f).map (HopfObj.antipode (X := (ScalarDiagrams.sourceHomology A).X) n)) ≫
        (comparison f g A n).inv := by
  rw [homologyHopfFunctor_obj_antipode]
  exact (ScalarBaseChange.successiveHomologyMap_homologyMap f g A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2
    (HopfObj.antipode (X := A.obj.X)) n).symm

/-- The actual successive counit-unit endomorphism. -/
def unitCounit (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (extendedComplex f g A).homology n ⟶ (extendedComplex f g A).homology n :=
  counit f g A n ≫ one f g A n

/-- The actual successive left convolution diagram uses constructed original Hopf operations. -/
def leftConvolution (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (extendedComplex f g A).homology n ⟶ (extendedComplex f g A).homology n :=
  (comparison f g A n).hom ≫
    (E g).map ((E f).map ((ComonObj.comul (X := (ScalarDiagrams.sourceHomology A).X) ≫
      HopfObj.antipode (X := (ScalarDiagrams.sourceHomology A).X) ▷
        (ScalarDiagrams.sourceHomology A).X ≫
      MonObj.mul (X := (ScalarDiagrams.sourceHomology A).X)) n)) ≫
    (comparison f g A n).inv

/-- The actual successive right convolution diagram has the same earned comparison. -/
def rightConvolution (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    (extendedComplex f g A).homology n ⟶ (extendedComplex f g A).homology n :=
  (comparison f g A n).hom ≫
    (E g).map ((E f).map ((ComonObj.comul (X := (ScalarDiagrams.sourceHomology A).X) ≫
      (ScalarDiagrams.sourceHomology A).X ◁
        HopfObj.antipode (X := (ScalarDiagrams.sourceHomology A).X) ≫
      MonObj.mul (X := (ScalarDiagrams.sourceHomology A).X)) n)) ≫
    (comparison f g A n).inv

/-- Both native convolution paths are earned from the actual original Hopf object. -/
theorem leftConvolution_eq_unitCounit (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    leftConvolution f g A n = unitCounit f g A n := by
  have h := congrFun (HopfObj.antipode_left (ScalarDiagrams.sourceHomology A).X) n
  simp only [leftConvolution, unitCounit, counit, one, h, Functor.map_comp, Category.assoc]

/-- The same native comparison proves the actual right convolution path. -/
theorem rightConvolution_eq_unitCounit (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    rightConvolution f g A n = unitCounit f g A n := by
  have h := congrFun (HopfObj.antipode_right (ScalarDiagrams.sourceHomology A).X) n
  simp only [rightConvolution, unitCounit, counit, one, h, Functor.map_comp, Category.assoc]

/-- The actual successive unit-counit diagram is identity on the twice-extended original unit. -/
theorem one_counit (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    one f g A n ≫ counit f g A n = 𝟙 _ := by
  have h := congrFun (BimonObj.one_counit (ScalarDiagrams.sourceHomology A).X) n
  simp only [one, counit, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, h, Functor.map_id]

/-- The actual successive counit-unit endomorphism is idempotent. -/
theorem unitCounit_idempotent (A : HopfEligible.{u, max v w x} R) (n : ℕ) :
    unitCounit f g A n ≫ unitCounit f g A n = unitCounit f g A n := by
  simp only [unitCounit, Category.assoc, one_counit, Category.id_comp]

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat.TowerDiagrams
