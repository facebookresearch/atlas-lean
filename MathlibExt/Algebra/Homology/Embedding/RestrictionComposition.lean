/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.CompositionClosure
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopyClosed

/-!
# Composition of restriction along shape embeddings

Successive restriction is the native restriction along the composite
index map. The complex comparison keeps every component and differential.
For images closed under both incoming and outgoing edges, actual chain
homotopies restrict through either route with the same components.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w₀ w₁ w₂

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)
  [e₁.IsRelIff] [e₂.IsRelIff]

/-- Successive native restrictions recover exactly the composite indices. -/
def restrictionCompIso (K : HomologicalComplex C c₂) :
    (K.restriction e₂).restriction e₁ ≅ K.restriction (e₁.comp e₂) :=
  Iso.refl _

/-- The native map restrictions have the same represented components. -/
theorem restrictionMap_comp_embedding {K L : HomologicalComplex C c₂} (f : K ⟶ L) :
    restrictionMap (restrictionMap f e₂) e₁ = restrictionMap f (e₁.comp e₂) := rfl

@[simp]
theorem restrictionCompIso_hom_f (K : HomologicalComplex C c₂) (i : I₀) :
    (restrictionCompIso e₁ e₂ K).hom.f i = 𝟙 (K.X (e₂.f (e₁.f i))) := rfl

end HomologicalComplex

namespace ComplexShape.Embedding

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)
  [e₁.IsRelIff] [e₂.IsRelIff]

/-- The native restriction functors compose through their unchanged
complexes and component maps. -/
def restrictionFunctorCompIso :
    e₂.restrictionFunctor C ⋙ e₁.restrictionFunctor C ≅
      (e₁.comp e₂).restrictionFunctor C :=
  NatIso.ofComponents (fun K => HomologicalComplex.restrictionCompIso e₁ e₂ K)
    (by intro K L f; simp [HomologicalComplex.restrictionCompIso])

end ComplexShape.Embedding

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  [DecidableRel c₀.Rel] [DecidableRel c₁.Rel] [DecidableRel c₂.Rel]
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)
  [e₁.IsTruncGE] [e₁.IsTruncLE] [e₂.IsTruncGE] [e₂.IsTruncLE]
  {K L : HomologicalComplex C c₂} {f g : K ⟶ L}

/-- Closed-image restriction of an actual homotopy agrees through both
embeddings and through their composite. -/
theorem restrictClosed_comp (h : _root_.Homotopy f g) :
    restrictClosed e₁ (restrictClosed e₂ h) = restrictClosed (e₁.comp e₂) h := by
  ext i j
  rfl

end Homotopy
