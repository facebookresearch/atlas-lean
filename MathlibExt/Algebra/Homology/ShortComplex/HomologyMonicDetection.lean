/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyEpicCoverage
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Injectivity on homology from the original opcycle maps

For a map of short complexes, the map on homology is monic exactly when
the target opcycle map and the original outgoing source map jointly detect
source opcycles. The proof applies the cycle-boundary coverage criterion
in the opposite category, using the native homology and biproduct charts.

The categories need only be preadditive, the two short complexes must have
homology, and the indicated binary biproduct must exist. Complex shapes
and the object, morphism and index universes remain arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]
  [HasBinaryBiproduct T.opcycles S.X₃]

/-- Target opcycles and the original source outgoing map jointly detect opcycles. -/
def homologyOpcycleDetection (φ : S ⟶ T) : S.opcycles ⟶ T.opcycles ⊞ S.X₃ :=
  biprod.lift (opcyclesMap φ) S.fromOpcycles

/-- The first projection retains the actual induced map on opcycles. -/
@[reassoc (attr := simp)]
theorem homologyOpcycleDetection_fst (φ : S ⟶ T) :
    homologyOpcycleDetection φ ≫ biprod.fst = opcyclesMap φ :=
  biprod.lift_fst _ _

/-- The second projection retains the original outgoing source map. -/
@[reassoc (attr := simp)]
theorem homologyOpcycleDetection_snd (φ : S ⟶ T) :
    homologyOpcycleDetection φ ≫ biprod.snd = S.fromOpcycles :=
  biprod.lift_snd _ _

/-- Injectivity on homology is equivalent to joint detection by target opcycles
and the original outgoing source map. This is the sharp dual of joint coverage
by source cycles and target boundaries. -/
theorem mono_homologyMap_iff_mono_opcycleDetection (φ : S ⟶ T) :
    Mono (homologyMap φ) ↔ Mono (homologyOpcycleDetection φ) := by
  letI : HasBinaryBiproduct T.op.cycles (Opposite.op S.X₃) :=
    hasBinaryBiproduct_of_iso T.cyclesOpIso.symm (Iso.refl (Opposite.op S.X₃))
  let e : Opposite.op (T.opcycles ⊞ S.X₃) ≅ T.op.cycles ⊞ Opposite.op S.X₃ :=
    biprod.opIso T.opcycles S.X₃ ≪≫
      biprod.mapIso T.cyclesOpIso.symm (Iso.refl (Opposite.op S.X₃))
  have hboundary : S.op.toCycles ≫ S.cyclesOpIso.hom = S.fromOpcycles.op := by
    rw [← S.fromOpcycles_op_cyclesOpIso_inv_assoc, Iso.inv_hom_id, comp_id]
  have hfac : (homologyOpcycleDetection φ).op =
      e.hom ≫ homologyCycleBoundaryCover (opMap φ) ≫ S.cyclesOpIso.hom := by
    apply (cancel_epi e.inv).1
    simp only [Iso.inv_hom_id_assoc]
    apply biprod.hom_ext'
    · dsimp only [e, Iso.trans, Iso.symm, Iso.refl, biprod.mapIso]
      simp only [Category.assoc, biprod.inl_map_assoc, biprod.inl_opIso_inv_assoc,
        ← op_comp, homologyOpcycleDetection_fst, inl_homologyCycleBoundaryCover_assoc]
      exact (cyclesOpIso_hom_naturality φ).symm
    · dsimp only [e, Iso.trans, Iso.symm, Iso.refl, biprod.mapIso]
      simp only [Category.assoc, biprod.inr_map_assoc, biprod.inr_opIso_inv_assoc,
        id_comp, ← op_comp, homologyOpcycleDetection_snd,
        inr_homologyCycleBoundaryCover_assoc]
      exact hboundary.symm
  have hcover : Epi ((homologyOpcycleDetection φ).op) ↔
      Epi (homologyCycleBoundaryCover (opMap φ)) := by
    rw [hfac, epi_comp_iff_of_epi, epi_comp_iff_of_isIso]
  calc
    Mono (homologyMap φ) ↔ Epi ((homologyMap φ).op) := (op_epi_iff _).symm
    _ ↔ Epi (homologyMap (opMap φ)) := by
      rw [homologyMap_op, epi_comp_iff_of_epi, epi_comp_iff_of_isIso]
    _ ↔ Epi (homologyCycleBoundaryCover (opMap φ)) :=
      epi_homologyMap_iff_epi_cycleBoundaryCover (opMap φ)
    _ ↔ Epi ((homologyOpcycleDetection φ).op) := hcover.symm
    _ ↔ Mono (homologyOpcycleDetection φ) := op_epi_iff _

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (φ : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i]
  [HasBinaryBiproduct (L.sc i).opcycles (K.sc i).X₃]

/-- In every complex shape and degree, monicity on homology is equivalent to
joint detection by the actual opcycle map and original outgoing source map. -/
theorem mono_homologyMap_iff_mono_opcycleDetection :
    Mono (homologyMap φ i) ↔
      Mono (ShortComplex.homologyOpcycleDetection
        ((shortComplexFunctor C c i).map φ)) :=
  ShortComplex.mono_homologyMap_iff_mono_opcycleDetection
    ((shortComplexFunctor C c i).map φ)

end HomologicalComplex
