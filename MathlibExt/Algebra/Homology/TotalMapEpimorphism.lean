/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Epimorphisms of total complexes

The original total coproduct inclusions detect equality. Epimorphic maps
on bicomplex cells therefore give epimorphic total components and an
epimorphic total-complex map. No exactness of infinite coproducts is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w₁ w₂ w

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I₁ : Type w₁} {I₂ : Type w₂} {I : Type w}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape I)
    [TotalComplexShape c₁ c₂ c] [DecidableEq I]
    {M N : HomologicalComplex₂ C c₁ c₂} [M.HasTotal c] [N.HasTotal c]
    (φ : M ⟶ N) (hφ : ∀ i r, Epi ((φ.f i).f r))

include hφ
/-- Cellwise epimorphisms give an epimorphism on each total component. -/
theorem totalMapComponent_epi_of_epi_components (n : I) :
    Epi ((total.map φ c).f n) := by
  constructor
  intro Z f g h
  apply total.hom_ext
  intro i r hir
  haveI := hφ i r
  apply (cancel_epi ((φ.f i).f r)).1
  simpa only [← Category.assoc, HomologicalComplex₂.ιTotal_map] using
    congrArg (fun m => M.ιTotal c i r n hir ≫ m) h

/-- The original total-complex map is epi when its bicomplex cells are epi. -/
theorem totalMap_epi_of_epi_components : Epi (total.map φ c) :=
  HomologicalComplex.epi_of_epi_f _
    (fun n => totalMapComponent_epi_of_epi_components c φ hφ n)

end HomologicalComplex₂
