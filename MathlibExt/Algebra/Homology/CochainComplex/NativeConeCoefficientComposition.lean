/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeCoefficientNaturality

/-!
# Coherent coefficient composition and interchange for original cone squares

The native additive cone comparisons compose in the original functor order.
An original strict source square and an arbitrary coefficient transformation
also commute on their actual native cone maps. These are equations of the
existing morphisms; no comparison, Arrow or triangle factory is introduced.

Every coefficient below is additive, but need not be exact or faithful.
Source: derived here from actual cone component and square-map laws.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE

namespace CochainComplex.NativeConeSquare

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [HasBinaryBiproducts E]
  {I J I' J' : CochainComplex C ℤ}

/-- **Two actual additive coefficients compose their native cone comparisons.**

For additive `F : C → D`, `G : D → E` and an original cochain map `φ`, the
comparison of `F ⋙ G` is the image of the original `F` comparison followed
by the native `G` comparison. All mapped complexes and cone maps are the
actual native objects, with independent category worlds and no exactness.

Source: derived here from the two component readers. -/
@[reassoc]
theorem coefficient_composition (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (φ : I ⟶ J) :
    (mappingCone.mapHomologicalComplexIso φ (F ⋙ G)).hom =
      (G.mapHomologicalComplex (.up ℤ)).map
          (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        (mappingCone.mapHomologicalComplexIso
          ((F.mapHomologicalComplex (.up ℤ)).map φ) G).hom := by
  ext q
  apply (mappingCone.ext_to_iff
    (φ := ((F ⋙ G).mapHomologicalComplex (.up ℤ)).map φ) q (q + 1) rfl _ _).2
  constructor
  · calc
      _ = G.map (F.map ((mappingCone.fst φ).1.v q (q + 1) rfl)) :=
        additiveConeComparison_fst_component (F ⋙ G) φ q (q + 1) rfl
      _ = G.map ((mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫
          (mappingCone.fst ((F.mapHomologicalComplex (.up ℤ)).map φ)).1.v
            q (q + 1) rfl) := by rw [additiveConeComparison_fst_component]
      _ = G.map ((mappingCone.mapHomologicalComplexIso φ F).hom.f q) ≫
          G.map ((mappingCone.fst ((F.mapHomologicalComplex (.up ℤ)).map φ)).1.v
            q (q + 1) rfl) := G.map_comp _ _
      _ = _ := by
        rw [Category.assoc, additiveConeComparison_fst_component]
  · calc
      _ = G.map (F.map ((mappingCone.snd φ).v q q (add_zero q))) :=
        additiveConeComparison_snd_component (F ⋙ G) φ q
      _ = G.map ((mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫
          (mappingCone.snd ((F.mapHomologicalComplex (.up ℤ)).map φ)).v
            q q (add_zero q)) := by rw [additiveConeComparison_snd_component]
      _ = G.map ((mappingCone.mapHomologicalComplexIso φ F).hom.f q) ≫
          G.map ((mappingCone.snd ((F.mapHomologicalComplex (.up ℤ)).map φ)).v
            q q (add_zero q)) := G.map_comp _ _
      _ = _ := by
        rw [Category.assoc, additiveConeComparison_snd_component]

/-- **Actual source-square maps and arbitrary coefficient maps interchange.**

Let `F,G : C → D` be additive and let `τ : F ⇒ G` be arbitrary. Supply an
actual original square `φ;b = a;ψ`. First applying the `F` source square
and then the coefficient square at `ψ` equals first applying the coefficient
square at `φ` and then the `G` source square. The two endpoint equalities are
native naturality of `τ_*`; neither a mixed square nor invertibility is input.

Source: native cone-map composition and original coefficient naturality. -/
theorem coefficient_source_interchange (F G : C ⥤ D)
    [F.Additive] [G.Additive] (τ : F ⟶ G)
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) :
    let H := F.mapHomologicalComplex (.up ℤ)
    let H' := G.mapHomologicalComplex (.up ℤ)
    let N := τ.mapHomologicalComplex (.up ℤ)
    mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
        (by rw [← H.map_comp, h, H.map_comp]) ≫
        mappingCone.map (H.map ψ) (H'.map ψ) (N.app I') (N.app J')
          (N.naturality ψ) =
      mappingCone.map (H.map φ) (H'.map φ) (N.app I) (N.app J)
          (N.naturality φ) ≫
        mappingCone.map (H'.map φ) (H'.map ψ) (H'.map a) (H'.map b)
          (by rw [← H'.map_comp, h, H'.map_comp]) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let H' := G.mapHomologicalComplex (.up ℤ)
  let N := τ.mapHomologicalComplex (.up ℤ)
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  congr 1
  · exact N.naturality a
  · exact N.naturality b

/-- **Two actual coefficient transformations retain their composition order.**

For additive `F,G,H : C → D` and arbitrary `τ : F ⇒ G`, `σ : G ⇒ H`, the
coefficient cone map of the composite native component maps equals the two
original native coefficient cone maps in their stated order. This is a
composition law for actual squares, without a new coefficient functor.

Source: the native cone-map composition law. -/
theorem coefficient_transformation_composition (F G H : C ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] (τ : F ⟶ G) (σ : G ⟶ H)
    (φ : I ⟶ J) :
    let A := F.mapHomologicalComplex (.up ℤ)
    let B := G.mapHomologicalComplex (.up ℤ)
    let C' := H.mapHomologicalComplex (.up ℤ)
    let N := τ.mapHomologicalComplex (.up ℤ)
    let M := σ.mapHomologicalComplex (.up ℤ)
    mappingCone.map (A.map φ) (C'.map φ) (N.app I ≫ M.app I) (N.app J ≫ M.app J)
        (by rw [← Category.assoc, N.naturality φ, Category.assoc,
          M.naturality φ, ← Category.assoc]) =
      mappingCone.map (A.map φ) (B.map φ) (N.app I) (N.app J) (N.naturality φ) ≫
        mappingCone.map (B.map φ) (C'.map φ) (M.app I) (M.app J) (M.naturality φ) := by
  exact mappingCone.map_comp _ _ _ _ _ _ _ _ _

end CochainComplex.NativeConeSquare
