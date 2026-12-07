/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveComplexCohomologyBound
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedCoefficientModel
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Finite cohomological dimension bounds the canonical total right-derived functor

For an additive functor with Grothendieck source, uniform ordinary right-derived
vanishing above d gives upper amplitude d on the actual canonical total derived
functor. The input needs only an upper cohomological bound. There is no lower
term or cohomological bound, no spectral-sequence convergence premise, and no
supplied outcome isomorphism.

The actual functorial K-injective factory provides a termwise-injective model
and its quasi-isomorphism unit. The existing injective-complex finite-CD theorem
bounds its termwise coefficient image. The existing canonical model/unit
comparison then identifies that same cohomology with the total derived value.
The source, coefficient, Grothendieck and derived-localization worlds are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wG wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C] [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ LD)
local notation "H" => DerivedCategory.homologyFunctor D
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)

/-- Uniform finite CD bounds canonical derived cohomology of an arbitrary upper-bounded complex. -/
theorem canonicalTotalRightDerived_cochain_isZero_above
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsLE b] (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsZero ((H n).obj (RF.obj (LC.obj (qC.obj K)))) := by
  let I := (CochainComplex.kInjectiveResolutionFunctor C).obj K
  let η := (CochainComplex.kInjectiveResolutionInclusion C).app K
  haveI : QuasiIso η := by dsimp only [η]; infer_instance
  haveI : I.IsKInjective := by dsimp only [I]; infer_instance
  haveI : ∀ q : ℤ, Injective (I.X q) := by dsimp only [I]; infer_instance
  have hI : ∀ q : ℤ, b < q → IsZero (I.homology q) := by
    intro q hq
    exact (K.isZero_of_isLE b q hq).of_iso
      (asIso (HomologicalComplex.homologyMap η q)).symm
  have hmodel := F.isZero_homology_map_of_rightDerivedVanishingAbove I b d hI hF n hn
  exact hmodel.of_iso (F.canonicalRightDerivedCoefficientModelCohomologyIso η n).symm

/-- The actual cochain input has total-derived upper amplitude b+d, without a lower bound. -/
theorem canonicalTotalRightDerived_cochain_isLE
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsLE b] (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) :
    (RF.obj (LC.obj (qC.obj K))).IsLE (b + (d : ℤ)) := by
  rw [DerivedCategory.isLE_iff]
  intro n hn
  exact F.canonicalTotalRightDerived_cochain_isZero_above K b d hF n hn

/-- Uniform finite CD gives upper amplitude on every object of the full derived category. -/
theorem canonicalTotalRightDerived_isLE
    (K : DerivedCategory C) (b : ℤ) [K.IsLE b] (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) : (RF.obj K).IsLE (b + (d : ℤ)) := by
  let A := DerivedCategory.Q.objPreimage K
  let eA := DerivedCategory.Q.objObjPreimageIso K
  haveI : A.IsLE b := by
    rw [← DerivedCategory.isLE_Q_obj_iff]
    exact DerivedCategory.TStructure.t.isLE_of_iso eA.symm b
  let e : LC.obj (qC.obj A) ≅ K := (DerivedCategory.quotientCompQhIso C).app A ≪≫ eA
  rw [DerivedCategory.isLE_iff]
  intro n hn
  exact (F.canonicalTotalRightDerived_cochain_isZero_above A b d hF n hn).of_iso
    ((H n).mapIso (RF.mapIso e)).symm

/-- Every strict degree above the upper-amplitude bound vanishes in the same total functor. -/
theorem canonicalTotalRightDerived_isZero_above
    (K : DerivedCategory C) (b : ℤ) [K.IsLE b] (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsZero ((H n).obj (RF.obj K)) := by
  letI := F.canonicalTotalRightDerived_isLE K b d hF
  exact (RF.obj K).isZero_of_isLE (b + (d : ℤ)) n hn

/-- Shift first and smart truncate second: the literal input has upper amplitude b+d. -/
theorem canonicalTotalRightDerived_shift_truncLE_isLE
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d) :
    (RF.obj ((DerivedCategory.TStructure.t.truncLE b).obj (A⟦s⟧))).IsLE (b + (d : ℤ)) :=
  F.canonicalTotalRightDerived_isLE _ b d hF

end CategoryTheory.Functor
