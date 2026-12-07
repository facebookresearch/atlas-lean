/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Constructor
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberBoundaryIndices

/-!
# The target-homotopy obstruction at a boundary index

The new constructor requires an actual homotopy on the target
restrictions. For the identity arrow on a nonzero complex supported at
an initial or isolated index, that target homotopy cannot exist for the
identity and zero cofiber maps. Composing it with the earned target
isomorphism would contract the native cofiber, contradicting its
already constructed nonzero homology class. No boundary contraction
is added by the map-homotopy constructor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber

universe w

namespace HomotopyCofiberMapHomotopyBoundary

open HomotopyCofiberBoundaryIndices

variable {ι : Type w} [DecidableEq ι] (c : ComplexShape ι) [DecidableRel c.Rel]
  (j : ι) (hNext : SourceNextZero (SingleFixture.X c j))

/-- An identity-to-zero target homotopy would contract the actual nonzero
cofiber through its earned target isomorphism. -/
theorem no_target_identity_zero_homotopy :
    ¬ Nonempty (Homotopy
      (inr (𝟙 (SingleFixture.X c j)) ≫ 𝟙 (SingleFixture.K c j))
      (inr (𝟙 (SingleFixture.X c j)) ≫ (0 : SingleFixture.K c j ⟶ SingleFixture.K c j))) := by
  rintro ⟨H⟩
  let e := SingleFixture.targetIso c j hNext
  have hc : Homotopy (𝟙 (SingleFixture.K c j)) 0 := by
    have h := H.compLeft e.inv
    simpa only [e, SingleFixture.targetIso, ← targetIsoOfSourceNextZero_hom
      (𝟙 (SingleFixture.X c j)) hNext, Category.assoc,
      Iso.inv_hom_id_assoc, Category.comp_id, comp_zero] using h
  exact SingleFixture.cofiber_not_contractible c j hNext ⟨hc⟩

example : ¬ Nonempty (Homotopy
    (inr (𝟙 (SingleFixture.X (ComplexShape.up ℕ) 0)) ≫
      𝟙 (SingleFixture.K (ComplexShape.up ℕ) 0))
    (inr (𝟙 (SingleFixture.X (ComplexShape.up ℕ) 0)) ≫
      (0 : SingleFixture.K (ComplexShape.up ℕ) 0 ⟶ SingleFixture.K (ComplexShape.up ℕ) 0))) :=
  no_target_identity_zero_homotopy (ComplexShape.up ℕ) 0 initialNextZero

example : ¬ Nonempty (Homotopy
    (inr (𝟙 (SingleFixture.X isolatedShape ())) ≫ 𝟙 (SingleFixture.K isolatedShape ()))
    (inr (𝟙 (SingleFixture.X isolatedShape ())) ≫
      (0 : SingleFixture.K isolatedShape () ⟶ SingleFixture.K isolatedShape ()))) :=
  no_target_identity_zero_homotopy isolatedShape () isolatedNextZero

end HomotopyCofiberMapHomotopyBoundary
