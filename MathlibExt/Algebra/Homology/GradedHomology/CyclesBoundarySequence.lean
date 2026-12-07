/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplexConnecting
public import MathlibExt.CategoryTheory.GradedObject.FlatTensorExact

/-!
# The actual graded boundary--cycle--homology sequence

The connecting map of the canonical cycles-complex sequence identifies
outgoing-image homology in degree `p + 1` with the incoming boundaries
in degree `p`. Its next map is the native cycle quotient. These maps
give a short exact sequence of nonnegative graded objects. The degree-zero
outgoing-image homology is zero by the complex shape.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex.GradedHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : ChainComplex C ℕ)

/-- The actual incoming-boundary homology family, with the native degree shift. -/
abbrev incomingImageHomology : GradedObject ℕ C :=
  fun p => (outgoingImageZeroComplex K).homology (p + 1)

/-- The canonical connecting maps and native cycle quotients form the graded sequence. -/
def cyclesBoundaryGradedSequence : ShortComplex (GradedObject ℕ C) :=
  ShortComplex.mk
    (fun p => (cyclesComplexSequence_shortExact K).δ (p + 1) p rfl)
    (fun p => homologyMap (cyclesComplexSequence K).f p)
    (by funext p; exact (cyclesComplexSequence_shortExact K).δ_comp (p + 1) p rfl)

/-- The actual boundary connecting map is monic, by its native boundary-coordinate formula. -/
theorem cyclesComplexSequence_δ_mono (p : ℕ) :
    Mono ((cyclesComplexSequence_shortExact K).δ (p + 1) p rfl) := by
  let O := outgoingImageZeroComplex K
  let Z := cyclesZeroComplex K
  let eO := O.zeroDifferentialHomologyIso (p + 1) (fun _ _ => rfl)
  let eZ := Z.zeroDifferentialHomologyIso p (fun _ _ => rfl)
  letI : Mono (boundaryCyclesMap K (p + 1) p) :=
    (boundariesCyclesHomologySequence_shortExact K (p + 1) p rfl).mono_f
  have hδ : (cyclesComplexSequence_shortExact K).δ (p + 1) p rfl =
      eO.hom ≫ boundaryCyclesMap K (p + 1) p ≫ eZ.inv := by
    apply (cancel_epi eO.inv).mp
    apply (cancel_mono eZ.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact cyclesComplexSequence_δ_homologyIso K p
  rw [hδ]
  infer_instance

/-- The actual graded map from zero-differential cycles to homology is the native quotient. -/
theorem homologyMap_cyclesComplexInclusion (p : ℕ) :
    homologyMap (cyclesComplexSequence K).f p =
      ((cyclesZeroComplex K).zeroDifferentialHomologyIso p (fun _ _ => rfl)).hom ≫
        K.homologyπ p := by
  let Z := cyclesZeroComplex K
  let f := (cyclesComplexSequence K).f
  have hc : cyclesMap f p = Z.iCycles p := by
    apply (cancel_mono (K.iCycles p)).mp
    rw [cyclesMap_i]
    rfl
  apply (cancel_epi (Z.homologyπ p)).mp
  rw [homologyπ_naturality,
    HomologicalComplex.ZeroDifferential.projection_homologyIso_assoc (fun _ _ => rfl) p, hc]

/-- The graded boundary--cycle--homology sequence is short exact componentwise. -/
theorem cyclesBoundaryGradedSequence_shortExact : (cyclesBoundaryGradedSequence K).ShortExact := by
  apply CategoryTheory.GradedObject.shortExact_of_components
  intro p
  refine
    { exact := (cyclesComplexSequence_shortExact K).homology_exact₁ (p + 1) p rfl
      mono_f := cyclesComplexSequence_δ_mono K p
      epi_g := ?_ }
  change Epi (homologyMap (cyclesComplexSequence K).f p)
  rw [homologyMap_cyclesComplexInclusion K p]
  infer_instance

/-- The outgoing-image complex has zero native homology in degree zero. -/
theorem outgoingImageZeroComplex_homology_zero :
    IsZero ((outgoingImageZeroComplex K).homology 0) := by
  let O := outgoingImageZeroComplex K
  let f : K.X 0 ⟶ O.X 0 := Abelian.factorThruImage (K.d 0 0)
  have hf : f = 0 := by
    apply (cancel_mono (Abelian.image.ι (K.d 0 0))).mp
    simp only [f, Abelian.image.fac, zero_comp]
    exact K.shape 0 0 (by simp [ComplexShape.down_Rel])
  have hX : IsZero (O.X 0) := IsZero.of_epi_eq_zero f hf
  have hCycles := IsZero.of_mono (O.iCycles 0) hX
  exact IsZero.of_epi (O.homologyπ 0) hCycles

end HomologicalComplex.GradedHomology
