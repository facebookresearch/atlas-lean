/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exact target composition of the canonical homology comparison of a split complex

An actual splitting gives local homology preservation for any additive
functor `F`. Applying a homology-preserving target `H` then gives the same
canonical comparison as applying `F ⋙ H` directly. The native left homology
data have the same represented cycle and homology objects, inclusions and
projections; the universal-property witnesses are unique.

The comparison keeps the original homology object and splitting. Neither
global homology preservation by `F` nor preservation of injectives by `H`
is required. Complex shapes and all three category universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE uI

namespace HomologicalComplex

private theorem leftHomologyData_eq_of_fields
    {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
    {S : ShortComplex C} (h₁ h₂ : S.LeftHomologyData)
    (hK : h₁.K = h₂.K) (hH : h₁.H = h₂.H)
    (hi : HEq h₁.i h₂.i) (hπ : HEq h₁.π h₂.π) : h₁ = h₂ := by
  rcases h₁ with ⟨K₁, H₁, i₁, π₁, wi₁, hk₁, wπ₁, hc₁⟩
  rcases h₂ with ⟨K₂, H₂, i₂, π₂, wi₂, hk₂, wπ₂, hc₂⟩
  dsimp at hK hH hi hπ
  cases hK
  cases hH
  cases hi
  cases hπ
  have hkernel : hk₁ = hk₂ := Subsingleton.elim _ _
  cases hkernel
  have hcokernel : hc₁ = hc₂ := Subsingleton.elim _ _
  cases hcokernel
  rfl

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} {c : ComplexShape I} {K : HomologicalComplex C c}
  (s : Splitting K) (F : C ⥤ D) [F.Additive]
  (H : D ⥤ E) [H.Additive] [H.PreservesHomology] (i : I)

/-- The canonical mapped homology of the same split source composes
with native exact target transport, retaining the original `F(HᵢK)` object. -/
@[reassoc]
theorem Splitting.mapHomologyIso_comp_hom :
    ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso H).hom ≫
        H.map (s.mapHomologyIso F i).hom = (s.mapHomologyIso (F ⋙ H) i).hom := by
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  letI := s.preservesLeftHomologyOf (F ⋙ H) i
  letI := s.preservesRightHomologyOf (F ⋙ H) i
  let h := (K.sc i).homologyData.left
  let hF := h.map F
  have hdata : hF.map H = h.map (F ⋙ H) := by
    apply leftHomologyData_eq_of_fields _ _ rfl rfl <;> rfl
  have hFiso : s.mapHomologyIso F i = hF.homologyIso := rfl
  have hFHiso : s.mapHomologyIso (F ⋙ H) i = (h.map (F ⋙ H)).homologyIso := rfl
  have hHiso := hF.mapHomologyIso_eq H
  rw [hFiso, hFHiso, hHiso, hdata]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- The inverse native comparison is the target image of the original
inverse split-homology comparison after the same transported homology map. -/
@[reassoc]
theorem Splitting.mapHomologyIso_comp_inv :
    (s.mapHomologyIso (F ⋙ H) i).inv ≫
        ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso H).hom =
      H.map (s.mapHomologyIso F i).inv := by
  apply (cancel_mono (H.map (s.mapHomologyIso F i).hom)).1
  rw [Category.assoc, s.mapHomologyIso_comp_hom F H i,
    Iso.inv_hom_id, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]

end HomologicalComplex
