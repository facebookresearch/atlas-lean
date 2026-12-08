/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingImageHomology
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberOutgoingBoundaryObstruction

/-!
# A nonzero crossing differential obstructs the incoming comparison

The existing native integer identity cone has an incoming differential
from degree -1 to degree zero with coefficient readout 1 in ZMod 4.
Restriction to nonnegative degrees has an outgoing-closed image, but its
incoming vanishing condition fails. No projection with the canonical
image component and zero outside component can commute with that actual
differential. The original noncontractibility obstruction is retained.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomotopyCofiberBoundaryIndices

namespace BoundaryVanishingNonzeroObstruction

abbrev e := ComplexShape.embeddingUpNat
abbrev F := HomotopyCofiberOutgoingBoundaryObstruction.extendedX
abbrev K := HomotopyCofiberOutgoingBoundaryObstruction.extendedIdentityCone
abbrev d := ComplexShape.up ℤ

def coefficientChart : F.X (0 : ℤ) ≅ A :=
  HomotopyCofiberOutgoingBoundaryObstruction.X.extendXIso e (i := 0) rfl ≪≫
    singleObjXSelf (ComplexShape.up ℕ) 0 A

theorem crossing_readout :
    coefficientChart.inv ≫ inlX (𝟙 F) (0 : ℤ) (-1) (by simp) ≫
        K.d (-1) 0 ≫ sndX (𝟙 F) 0 ≫ coefficientChart.hom = 𝟙 A := by
  rw [d_sndX_assoc (𝟙 F) (-1) 0 (by simp)]
  simp [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

theorem crossing_d_nonzero : K.d (-1) 0 ≠ 0 := by
  intro h
  have hr := crossing_readout
  rw [h] at hr
  have hv := congrArg (fun f : A ⟶ A => f (1 : R)) hr
  have h10 : (1 : R) = 0 := hv.symm.trans (by simp)
  exact (by decide : (1 : R) ≠ 0) h10

theorem incoming_at_zero_fails :
    ¬ (e.BoundaryGE (0 : ℕ) → K.d (d.prev (e.f 0)) (e.f 0) = 0) := by
  intro h
  have hrel : d.Rel (-1) (e.f 0) := by simp
  have hb : e.BoundaryGE (0 : ℕ) := e.boundaryGE hrel (by
    intro i hi
    change (i : ℤ) = -1 at hi
    omega)
  have hp := d.prev_eq' hrel
  have hz := h hb
  exact crossing_d_nonzero (by simpa only [hp] using hz)

theorem native_hasLift_identity_fails : ¬ e.HasLift (𝟙 (K.restriction e)) := by
  intro h
  exact incoming_at_zero_fails ((incomingBoundaryVanishing_iff_hasLift K e).2 h 0)

def outgoingInclusion :=
  ιStupidTruncOfBoundaryVanishing K e (outgoingBoundaryVanishing_of_isTruncGE K e)

/-- The actual chain-map commutation equation excludes the canonical
incoming projection, independently of a geometric closure argument. -/
theorem no_canonical_projection
    (p : K ⟶ K.stupidTrunc e)
    (himage : p.f (0 : ℤ) = (K.stupidTruncXIso e (i := 0) rfl).inv)
    (houtside : p.f (-1) = 0) : False := by
  have hc := p.comm (-1) 0
  rw [houtside, zero_comp, himage] at hc
  apply crossing_d_nonzero
  apply (cancel_mono (K.stupidTruncXIso e (i := 0) rfl).inv).1
  simpa only [zero_comp] using hc.symm

example : e.IsTruncGE := inferInstance
example : ¬ e.IsTruncLE := HomotopyCofiberOutgoingBoundaryObstruction.not_incomingClosed

example : ¬ Nonempty
    (HomotopyCofiberOutgoingBoundaryObstruction.extendedK ≅ K) :=
  HomotopyCofiberOutgoingBoundaryObstruction.no_extension_comparison

end BoundaryVanishingNonzeroObstruction
