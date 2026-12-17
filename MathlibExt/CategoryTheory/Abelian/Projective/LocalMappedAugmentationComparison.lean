/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.LocalMappedResolution

/-!
**Mapped augmentation naturality and local quasi-isomorphism transfer.**

For an additive functor $F:C\to D$ and a supplied projective-resolution
morphism $\phi:P\to P'$ over $g:X\to X'$, the two actual mapped augmentations
commute with $F(\phi)$ and the single-object map of $F(g)$.

When the given chain comparison and base map are isomorphisms, local
augmentation exactness transfers from the second actual model to the first.
The hypotheses concern the supplied comparisons, not a desired Ext isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {X X' : C}
  {P : ProjectiveResolution X} {P' : ProjectiveResolution X'} {g : X ⟶ X'}

/-- **The actual mapped augmentation square of a supplied comparison.**

For $\phi:P\to P'$ over $g:X\to X'$, the image of its chain map
intertwines the mapped augmentations and the single-object map of $F(g)$.
The statement has no local exactness or image-projectivity premise.

Source: derived here.
-/
@[reassoc]
theorem localMappedAugmentation_naturality (φ : Hom P P' g) :
    (F.mapHomologicalComplex (.down ℕ)).map φ.hom ≫ localMappedAugmentation F P' =
      localMappedAugmentation F P ≫ (ChainComplex.single₀ D).map (F.map g) := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  have h : φ.hom.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  change F.map (φ.hom.f 0) ≫ (F.map (P'.π.f 0) ≫ 𝟙 _) =
    (F.map (P.π.f 0) ≫ 𝟙 _) ≫ F.map g
  simp only [Category.comp_id]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg F.map h

/-- **Local augmentation quasi-isomorphism transfers along actual isomorphisms.**

For a supplied comparison $\phi$ whose chain map and base map are isomorphisms,
if the mapped augmentation of $P'$ is a quasi-isomorphism then so is that of $P$.
The conclusion is earned from the displayed augmentation square and the actual comparisons.

Source: derived here.
-/
theorem localMappedAugmentation_quasiIso_of_comparison (φ : Hom P P' g)
    [IsIso φ.hom] [IsIso g] (hπ' : QuasiIso (localMappedAugmentation F P')) :
    QuasiIso (localMappedAugmentation F P) := by
  letI : QuasiIso (localMappedAugmentation F P') := hπ'
  have hπ : QuasiIso
      (localMappedAugmentation F P ≫ (ChainComplex.single₀ D).map (F.map g)) := by
    rw [← localMappedAugmentation_naturality F φ]
    infer_instance
  letI : QuasiIso
      (localMappedAugmentation F P ≫ (ChainComplex.single₀ D).map (F.map g)) := hπ
  exact HomologicalComplex.quasiIso_of_comp_right
    (localMappedAugmentation F P) ((ChainComplex.single₀ D).map (F.map g))

end CategoryTheory.ProjectiveResolution
