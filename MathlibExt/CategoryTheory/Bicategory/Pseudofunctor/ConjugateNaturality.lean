/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import MathlibExt.CategoryTheory.Bicategory.Conjugate.Basic

/-!
# Pseudofunctors preserve native conjugate maps

Conjugation is the original unit/two-cell/counit pasting between two
actual adjunctions. Mapping that pasting retains the pseudofunctor's
identity and composition corrections in both mapped cap pairs. The
native whiskering, associator and unitor equations cancel precisely
those corrections, giving the conjugate of the mapped arbitrary
two-cell. No invertibility of the two-cell or the caps is required.

The inverse conjugate comparison follows by injectivity of the actual
conjugate Hom equivalence. All six source and target universe levels
remain independent.
-/

public section

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)
  {a b : B} {l₀ l₁ : a ⟶ b} {r₀ r₁ : b ⟶ a}

/-- The image of the original native conjugate cap word contains
both actual mapped cap pairs. All original identity and compositor
corrections occur explicitly, including the independently mapped unit
of the second adjunction and counit of the first. -/
theorem map_conjugateEquiv_caps_native
    (J₀ : l₀ ⊣ r₀) (J₁ : l₁ ⊣ r₁) (α : l₁ ⟶ l₀) :
    F.map₂ (conjugateEquiv J₀ J₁ α) =
      (ρ_ (F.map r₀)).inv ≫
        F.map r₀ ◁ ((F.mapId a).inv ≫ F.map₂ J₁.unit ≫
          (F.mapComp l₁ r₁).hom) ≫
        F.map r₀ ◁ (F.map₂ α ▷ F.map r₁) ≫
        (α_ (F.map r₀) (F.map l₀) (F.map r₁)).inv ≫
        ((F.mapComp r₀ l₀).inv ≫ F.map₂ J₀.counit ≫
          (F.mapId b).hom) ▷ F.map r₁ ≫
        (λ_ (F.map r₁)).hom := by
  rw [conjugateEquiv_apply']
  simp [F.map₂_iso_inv]

/-- The inverse native conjugate Hom map is preserved on every
arbitrary right-adjoint two-cell. Injectivity of the genuine target
Hom equivalence retains the original source inverse, rather than
identifying adjunction-choice records. -/
theorem map_conjugateEquiv_symm_native
    (J₀ : l₀ ⊣ r₀) (J₁ : l₁ ⊣ r₁) (β : r₀ ⟶ r₁) :
    F.map₂ ((conjugateEquiv J₀ J₁).symm β) =
      (conjugateEquiv (F.mapAdjunction J₀) (F.mapAdjunction J₁)).symm (F.map₂ β) := by
  apply (conjugateEquiv (F.mapAdjunction J₀) (F.mapAdjunction J₁)).injective
  rw [F.conjugate_map₂ J₀ J₁,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The same actual cap-preserving comparison maps a native
conjugate isomorphism to the conjugate of its entire mapped
isomorphism. Both native Hom arrows are retained. -/
theorem map_conjugateIsoEquiv_native
    (J₀ : l₀ ⊣ r₀) (J₁ : l₁ ⊣ r₁) (i : l₁ ≅ l₀) :
    F.map₂Iso (conjugateIsoEquiv J₀ J₁ i) =
      conjugateIsoEquiv (F.mapAdjunction J₀) (F.mapAdjunction J₁) (F.map₂Iso i) := by
  apply Iso.ext
  exact (F.conjugate_map₂ J₀ J₁ i.hom).symm

/-- The independent inverse isomorphism correspondence has the
same original cap-preserving map, with its two genuine Hom arrows
and the source inverse conjugate equivalence retained. -/
theorem map_conjugateIsoEquiv_symm_native
    (J₀ : l₀ ⊣ r₀) (J₁ : l₁ ⊣ r₁) (i : r₀ ≅ r₁) :
    F.map₂Iso ((conjugateIsoEquiv J₀ J₁).symm i) =
      (conjugateIsoEquiv (F.mapAdjunction J₀) (F.mapAdjunction J₁)).symm
        (F.map₂Iso i) := by
  apply Iso.ext
  exact F.map_conjugateEquiv_symm_native J₀ J₁ i.hom

end CategoryTheory.Pseudofunctor
