/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalHomotopyCompletion

/-!
# Naturality in cofinal column indices

A natural transformation between cofinal index functors induces a map of
their finite-column towers and homotopy limits. Both completion maps from
the full negative product agree under this map, so its homology map is the
isomorphism obtained from the two completion comparisons.

Index changes compose in the same order as the index transformations and
commute with compatible maps of the mixed models.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalIndexNaturality

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p)
  {ι κ : ℕᵒᵖ ⥤ ℕᵒᵖ} [ι.Initial] [κ.Initial] (a : ι ⟶ κ)

def map : CofinalHomotopyCompletion.holim M ι ⟶ CofinalHomotopyCompletion.holim M κ :=
  CochainComplex.sequentialHomotopyLimitMap
    (Functor.whiskerRight a (ColumnTower.tower M))

@[reassoc]
theorem strict_naturality :
    (CofinalColumnLimit.strictIso M ι).hom ≫
        limMap (Functor.whiskerRight a (ColumnTower.tower M)) =
      (CofinalColumnLimit.strictIso M κ).hom := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limMap_π, ← Category.assoc,
    CofinalColumnLimit.strictIso_hom_π, CofinalColumnLimit.strictIso_hom_π]
  exact FiniteColumns.projection_bonding M (leOfHom (a.app n).unop)

@[reassoc]
theorem comparison_naturality :
    CofinalHomotopyCompletion.comparison M ι ≫ map M a =
      CofinalHomotopyCompletion.comparison M κ := by
  simp only [CofinalHomotopyCompletion.comparison, map, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_naturality,
    ← Category.assoc, strict_naturality]

@[reassoc]
theorem homology_naturality (q : ℤ) :
    (CofinalHomotopyCompletion.homologyIso M ι q).hom ≫
        homologyMap (map M a) q =
      (CofinalHomotopyCompletion.homologyIso M κ q).hom := by
  simp only [CofinalHomotopyCompletion.homologyIso_hom]
  rw [← homologyMap_comp, comparison_naturality]

/-- The induced homology map uses the two canonical completion comparisons. -/
def homologyIso (q : ℤ) :
    (CofinalHomotopyCompletion.holim M ι).homology q ≅
      (CofinalHomotopyCompletion.holim M κ).homology q :=
  (CofinalHomotopyCompletion.homologyIso M ι q).symm ≪≫
    CofinalHomotopyCompletion.homologyIso M κ q

@[simp]
theorem homologyIso_hom (q : ℤ) : (homologyIso M (ι := ι) (κ := κ) q).hom =
    homologyMap (map M a) q := by
  apply (cancel_epi (CofinalHomotopyCompletion.homologyIso M ι q).hom).1
  rw [homologyIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp, homology_naturality]

instance homologyMap_isIso (q : ℤ) : IsIso (homologyMap (map M a) q) := by
  rw [← homologyIso_hom M a q]
  infer_instance

@[reassoc]
theorem homology_inverse_naturality (q : ℤ) :
    homologyMap (map M a) q ≫ (CofinalHomotopyCompletion.homologyIso M κ q).inv =
      (CofinalHomotopyCompletion.homologyIso M ι q).inv := by
  apply (cancel_epi (CofinalHomotopyCompletion.homologyIso M ι q).hom).1
  rw [← Category.assoc, homology_naturality, Iso.hom_inv_id,
    Iso.hom_inv_id]

theorem map_identity (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) [ι.Initial] :
    map M (𝟙 ι) = 𝟙 (CofinalHomotopyCompletion.holim M ι) := by
  have h : Functor.whiskerRight (𝟙 ι) (ColumnTower.tower M) =
      𝟙 (CofinalColumnLimit.tower M ι) := by
    ext n
    simp
  change (CochainComplex.sequentialHomotopyLimitFunctor).map
    (Functor.whiskerRight (𝟙 ι) (ColumnTower.tower M)) = _
  rw [h]
  exact Functor.map_id _ _

theorem map_comp {τ : ℕᵒᵖ ⥤ ℕᵒᵖ} [τ.Initial] (b : κ ⟶ τ) :
    map M a ≫ map M b = map M (a ≫ b) := by
  change (CochainComplex.sequentialHomotopyLimitFunctor).map
      (Functor.whiskerRight a (ColumnTower.tower M)) ≫
      (CochainComplex.sequentialHomotopyLimitFunctor).map
        (Functor.whiskerRight b (ColumnTower.tower M)) = _
  rw [← Functor.map_comp]
  congr 1
  ext n
  exact ((ColumnTower.tower M).map_comp (a.app n) (b.app n)).symm

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex)
  (hg : IsNegativeCyclicMap f p M N g)

/-- Index changes and normalized model maps commute before passing to homology. -/
@[reassoc]
theorem map_model_square :
    map M a ≫ CofinalHomotopyCompletion.map M κ N f g hg =
      CofinalHomotopyCompletion.map M ι N f g hg ≫ map N a := by
  change (CochainComplex.sequentialHomotopyLimitFunctor).map _ ≫
      (CochainComplex.sequentialHomotopyLimitFunctor).map _ =
    (CochainComplex.sequentialHomotopyLimitFunctor).map _ ≫
      (CochainComplex.sequentialHomotopyLimitFunctor).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext n
  exact (ColumnTower.map M N f g hg).naturality (a.app n)

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalIndexNaturality
