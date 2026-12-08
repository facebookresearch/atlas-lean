/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberBoundaryIndices

/-!
# Incoming closure is necessary for cofiber extension

The natural embedding of nonnegative cochains into integer cochains is
outgoing-closed but not incoming-closed. Its initial target has an ambient
predecessor -1 outside the image. The identity cofiber of the degree-zero
ZMod4 complex is noncontractible before extension, and extension by zero
preserves that obstruction. The cofiber of the extended identity is
instead the native contractible integer identity cone. Thus these two
actual complexes are not isomorphic and no extension comparison is
claimed without the incoming-closure hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomotopyCofiberBoundaryIndices

namespace HomotopyCofiberOutgoingBoundaryObstruction

abbrev e := ComplexShape.embeddingUpNat
abbrev X := SingleFixture.X (ComplexShape.up ℕ) 0
abbrev sourceK := SingleFixture.K (ComplexShape.up ℕ) 0
abbrev extendedK : CochainComplex (ModuleCat R) ℤ := sourceK.extend e
abbrev extendedX : CochainComplex (ModuleCat R) ℤ := X.extend e
abbrev extendedIdentityCone := homotopyCofiber (𝟙 extendedX)

example : e.IsTruncGE := inferInstance

theorem not_incomingClosed : ¬ e.IsTruncLE := by
  intro h
  letI := h
  have hr : (ComplexShape.up ℤ).Rel (-1) (e.f 0) := by simp [e]
  obtain ⟨i, hi⟩ := e.mem_prev hr
  change (i : ℤ) = -1 at hi
  omega

theorem extendedK_not_contractible : ¬ Nonempty (Homotopy (𝟙 extendedK) 0) := by
  rintro ⟨h⟩
  have he : Homotopy (HomologicalComplex.extendMap (𝟙 sourceK) e)
      (HomologicalComplex.extendMap (0 : sourceK ⟶ sourceK) e) := by
    simpa only [HomologicalComplex.extendMap_id, HomologicalComplex.extendMap_zero] using h
  exact SingleFixture.cofiber_not_contractible (ComplexShape.up ℕ) 0 initialNextZero
    ⟨he.ofExtend⟩

/-- The native integer identity cone has its established contraction. -/
def integerIdentityContraction : Homotopy (𝟙 extendedIdentityCone) 0 :=
  CochainComplex.mappingCone.homotopyToZeroOfId extendedX

theorem no_extension_comparison : ¬ Nonempty (extendedK ≅ extendedIdentityCone) := by
  rintro ⟨i⟩
  have h := (integerIdentityContraction.compLeft i.hom).compRight i.inv
  have hc : Homotopy (𝟙 extendedK) 0 := by
    simpa only [Category.comp_id, Category.assoc, Iso.hom_inv_id,
      comp_zero, zero_comp] using h
  exact extendedK_not_contractible ⟨hc⟩

example : ¬ Nonempty (extendedK ≅ extendedIdentityCone) := no_extension_comparison

end HomotopyCofiberOutgoingBoundaryObstruction
