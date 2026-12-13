/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModelResolutionIso
public import MathlibExtTest.Algebra.Homology.CartanEilenberg.IntegerZeroColumnUnit

/-!
# The original residue-four unit under an actual CE resolution isomorphism

Both CE records and their augmentation-preserving bicomplex isomorphism
are supplied. The original single-cycle and injective-resolution unit
form the early class before the new comparison. The standard computing
square preserves that class, its nonzero readout and its actual round trip.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.SpecifiedCE
open MathlibExtTest.CartanEilenberg.IntegerZeroColumnUnit

namespace MathlibExtTest.CartanEilenberg.IntegerResolutionModelIsoTests

local notation "F" => (𝟭 (ModuleCat ℤ))
local notation "P" => totalModels F

variable (QA QB : CochainComplex.InjectiveCartanEilenbergResolutionInt complex)
  [(F.op.mapBicomplexInt QA.bicomplex).HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt QB.bicomplex).HasTotal (.down ℤ)]
  (e : QA.bicomplex ≅ QB.bicomplex)
  (he : colZeroMap e.hom ≫ QB.aug = QA.aug)

/-- The new comparison is the actual page-two map of the earned native model isomorphism. -/
def comparison := resolutionPageIso QA QB e he P
  (by infer_instance) (by infer_instance) F 2 (by omega) (0, 0)

/-- The original native unit has the same page image in both supplied CE records. -/
theorem comparison_unit : nativeUnitInput QA ≫ (comparison QA QB e he).hom =
    nativeUnitInput QB := by
  apply (cancel_mono (QB.secondFamilyPageTwoDerivedIso F 0 0).hom).1
  dsimp only [comparison]
  rw [Category.assoc, resolutionPageIso_computing QA QB e he P
    (by infer_instance) (by infer_instance) F 0 0,
    nativeUnitInput_comparison QA, nativeUnitInput_comparison QB]

/-- The literal original unit class is preserved by the native comparison map. -/
theorem comparison_earlyClass : (comparison QA QB e he).hom (earlyClass QA) = earlyClass QB := by
  have h := congrArg (fun f => f (1 : ZMod 4))
    (congrArg (fun f => inputClass ≫ f) (comparison_unit QA QB e he))
  simpa only [Category.assoc, ModuleCat.comp_apply, earlyClass] using h

/-- The transported original class reads one through the actual target reader. -/
theorem comparison_read : reader QB ((comparison QA QB e he).hom (earlyClass QA)) =
    (1 : ZMod 4) := by rw [comparison_earlyClass, earlyClass_read]

/-- The actual comparison does not kill the original residue-four unit. -/
theorem comparison_nonzero : (comparison QA QB e he).hom (earlyClass QA) ≠ 0 := by
  intro hzero
  have h := comparison_read QA QB e he
  rw [hzero] at h
  change (reader QB).hom 0 = (1 : ZMod 4) at h
  rw [map_zero] at h
  exact (by decide : (0 : ZMod 4) ≠ 1) h

/-- The original nonzero class returns under the actual inverse comparison. -/
theorem comparison_roundtrip :
    (comparison QA QB e he).inv ((comparison QA QB e he).hom (earlyClass QA)) =
      earlyClass QA := by
  have h := congrArg (fun f => f (earlyClass QA)) (comparison QA QB e he).hom_inv_id
  simpa only [ModuleCat.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

end MathlibExtTest.CartanEilenberg.IntegerResolutionModelIsoTests
