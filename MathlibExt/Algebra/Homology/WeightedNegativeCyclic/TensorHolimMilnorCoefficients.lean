/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorMilnorCoefficients

/-!
# Tensor coefficients preserve the native negative-cyclic holim Milnor maps

The actual negative-product completion comparison transports the coefficient
Milnor sequence to the native truncation holim. The middle map is native
homology of the earned shifted-cone coefficient map. Its lim¹ injection
and finite-homology edge retain their original maps in this transport.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorHolimMilnorCoefficients

variable {R : Type u} [CommRing R] (U : ModuleCat.{u} R)
  [Module.Finite R U] [Module.Projective R U]
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)
  (N : NegativeCyclicModel (TensorCoefficients.graded U G) p) (n : ℤ)

local notation "Φ" => (ModuleCat.tensorBifunctorAt R).obj U
local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

/-- The middle holim coefficient map uses the native exact-functor
homology comparison and the actual shifted-cone coefficient isomorphism. -/
def middleMap :
    Φ.obj ((HomotopyCompletion.holim M).homology n) ⟶
      (HomotopyCompletion.holim N).homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app
    (HomotopyCompletion.holim M)).inv ≫
      homologyMap (TensorCompletionCoefficients.holimIso U M N).hom n

/-- The original full negative-product and native holim homology maps
preserve the actual coefficient completion square. -/
@[reassoc]
theorem completion_homology_square :
    Φ.map (HomotopyCompletion.homologyIso M n).hom ≫ middleMap U M N n =
      TensorMilnorCoefficients.middleMap U M N n ≫
        (HomotopyCompletion.homologyIso N n).hom := by
  simp only [middleMap, TensorMilnorCoefficients.middleMap, HomotopyCompletion.homologyIso,
    asIso_hom, Category.assoc]
  rw [← Category.assoc,
    (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality
      (HomotopyCompletion.comparison M), Category.assoc, ← homologyMap_comp,
    TensorCompletionCoefficients.comparison_naturality, homologyMap_comp]

/-- The original holim Milnor sequences have their earned coefficient
isomorphism, transported through the actual completion maps. -/
def sequenceIso :
    (CompletionMilnor.holimSequence M n).map Φ ≅ CompletionMilnor.holimSequence N n :=
  Φ.mapShortComplex.mapIso (CompletionMilnor.holimSequenceIso M n).symm ≪≫
    TensorMilnorCoefficients.sequenceIso U M N n ≪≫
      CompletionMilnor.holimSequenceIso N n

/-- The preceding-homology lim¹ endpoint remains the same actual tensor
coefficient comparison under the native holim transport. -/
@[simp]
theorem sequenceIso_first :
    (sequenceIso U M N n).hom.τ₁ = (TensorMilnorCoefficients.leftIso U M N n).hom := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₁,
    CompletionMilnor.holimSequenceIso, ShortComplex.isoMk_hom_τ₁, ShortComplex.isoMk_inv_τ₁,
    Iso.refl_hom, Φ.map_id, Category.id_comp, Category.comp_id,
    TensorMilnorCoefficients.sequenceIso_first]

/-- The current-homology limit endpoint retains its original tensor
coefficient chart under the same transport. -/
@[simp]
theorem sequenceIso_last :
    (sequenceIso U M N n).hom.τ₃ = (TensorMilnorCoefficients.rightIso U M N n).hom := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₃,
    CompletionMilnor.holimSequenceIso, ShortComplex.isoMk_hom_τ₃, ShortComplex.isoMk_inv_τ₃,
    Iso.refl_hom, Φ.map_id, Category.id_comp, Category.comp_id,
    TensorMilnorCoefficients.sequenceIso_last]

/-- The transported middle component is native homology of the actual
shifted-cone coefficient map, with no chosen output isomorphism. -/
@[simp]
theorem sequenceIso_middle : (sequenceIso U M N n).hom.τ₂ = middleMap U M N n := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₂,
    CompletionMilnor.holimSequenceIso, ShortComplex.isoMk_hom_τ₂, ShortComplex.isoMk_inv_τ₂,
    TensorMilnorCoefficients.sequenceIso_middle]
  apply (cancel_epi (Φ.map (HomotopyCompletion.homologyIso M n).hom)).1
  rw [← Category.assoc, ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id, Category.id_comp,
    completion_homology_square]

/-- The actual native holim connecting map commutes with finite-projective
coefficients and the original preceding lim¹ endpoint map. -/
@[reassoc]
theorem injection_square :
    (TensorMilnorCoefficients.leftIso U M N n).hom ≫ CompletionMilnor.holimInjection N n =
      Φ.map (CompletionMilnor.holimInjection M n) ≫ middleMap U M N n := by
  have h := (sequenceIso U M N n).hom.comm₁₂
  simpa only [sequenceIso_first, sequenceIso_middle, CompletionMilnor.holimSequence] using h

/-- The actual holim finite-homology edge retains its original coefficient
comparison, including the same current tower limit. -/
@[reassoc]
theorem edge_square :
    middleMap U M N n ≫ CompletionMilnor.holimEdge N n =
      Φ.map (CompletionMilnor.holimEdge M n) ≫
        (TensorMilnorCoefficients.rightIso U M N n).hom := by
  have h := (sequenceIso U M N n).hom.comm₂₃
  simpa only [sequenceIso_middle, sequenceIso_last, CompletionMilnor.holimSequence] using h

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorHolimMilnorCoefficients
