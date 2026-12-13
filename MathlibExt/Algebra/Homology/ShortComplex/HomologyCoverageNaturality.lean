/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyEpicCoverage
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyMonicDetection

/-!
# Naturality of homology cycle coverage and opcycle detection

A commuting square of maps between short complexes induces a commuting
square on the joint source-cycle/target-boundary cover. Dually it induces
a square on joint target-opcycle/source-outgoing detection. The second
summand uses the original first or third component of the square, rather
than a new homology model.

Only the indicated binary biproducts, actual homology and a preadditive
category are needed. No component of the square is required to be invertible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T S' T' : ShortComplex C}
  [S.HasHomology] [T.HasHomology] [S'.HasHomology] [T'.HasHomology]

section Coverage

variable [HasBinaryBiproduct S.cycles T.X₁] [HasBinaryBiproduct S'.cycles T'.X₁]

/-- The original cycle and boundary cover is natural in a commuting square
of short-complex maps, with its two actual summand maps. -/
@[reassoc]
theorem homologyCycleBoundaryCover_naturality
    (φ : S ⟶ T) (φ' : S' ⟶ T') (α : S ⟶ S') (β : T ⟶ T')
    (w : φ ≫ β = α ≫ φ') :
    homologyCycleBoundaryCover φ ≫ cyclesMap β =
      biprod.map (cyclesMap α) β.τ₁ ≫ homologyCycleBoundaryCover φ' := by
  apply biprod.hom_ext'
  · simp only [Category.assoc, inl_homologyCycleBoundaryCover_assoc,
      biprod.inl_map_assoc, inl_homologyCycleBoundaryCover]
    rw [← cyclesMap_comp, ← cyclesMap_comp, w]
  · simp only [Category.assoc, inr_homologyCycleBoundaryCover_assoc,
      biprod.inr_map_assoc, inr_homologyCycleBoundaryCover]
    exact toCycles_naturality β

end Coverage

section Detection

variable [HasBinaryBiproduct T.opcycles S.X₃] [HasBinaryBiproduct T'.opcycles S'.X₃]

/-- Joint opcycle detection is natural in the same original commuting square.
The outgoing-source component is the actual third component of α. -/
@[reassoc]
theorem homologyOpcycleDetection_naturality
    (φ : S ⟶ T) (φ' : S' ⟶ T') (α : S ⟶ S') (β : T ⟶ T')
    (w : φ ≫ β = α ≫ φ') :
    homologyOpcycleDetection φ ≫ biprod.map (opcyclesMap β) α.τ₃ =
      opcyclesMap α ≫ homologyOpcycleDetection φ' := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, homologyOpcycleDetection_fst_assoc,
      homologyOpcycleDetection_fst]
    rw [← opcyclesMap_comp, ← opcyclesMap_comp, w]
  · simp only [Category.assoc, biprod.map_snd, homologyOpcycleDetection_snd_assoc,
      homologyOpcycleDetection_snd]
    exact (fromOpcycles_naturality α).symm

end Detection

end CategoryTheory.ShortComplex
