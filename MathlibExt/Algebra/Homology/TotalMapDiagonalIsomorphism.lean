/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Isomorphisms on one total diagonal

A bicomplex morphism that is an isomorphism on every cell of one total
diagonal induces an isomorphism on that total component. The inverse is
the coproduct descent of the inverse cell maps on that diagonal.
There is no requirement on cells outside it.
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

/-- Isomorphisms on the n-diagonal give an isomorphism on the n-th total component. -/
theorem totalMapComponent_isIso_of_isIso_diagonal (φ : M ⟶ N) (n : I)
    (hφ : ∀ i r, ComplexShape.π c₁ c₂ c (i, r) = n → IsIso ((φ.f i).f r)) :
    IsIso ((total.map φ c).f n) := by
  let ψ : ∀ i r, ComplexShape.π c₁ c₂ c (i, r) = n → (N.X i).X r ⟶ (M.X i).X r :=
    fun i r hir => letI := hφ i r hir; inv ((φ.f i).f r)
  let g : (N.total c).X n ⟶ (M.total c).X n :=
    N.toGradedObject.descMapObj (ComplexShape.π c₁ c₂ c)
      (fun ir hir => ψ ir.1 ir.2 hir ≫ M.ιTotal c ir.1 ir.2 n hir)
  have hg (i : I₁) (r : I₂) (hir : ComplexShape.π c₁ c₂ c (i, r) = n) :
      N.ιTotal c i r n hir ≫ g = ψ i r hir ≫ M.ιTotal c i r n hir := by
    change N.toGradedObject.ιMapObj (ComplexShape.π c₁ c₂ c) (i, r) n hir ≫
        N.toGradedObject.descMapObj (ComplexShape.π c₁ c₂ c) _ = _
    rw [GradedObject.ι_descMapObj]
  let e : (M.total c).X n ≅ (N.total c).X n :=
    { hom := (total.map φ c).f n
      inv := g
      hom_inv_id := by
        apply total.hom_ext
        intro i r hir
        haveI := hφ i r hir
        have hψ : ψ i r hir = inv ((φ.f i).f r) := rfl
        rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc, hg,
          ← Category.assoc, hψ, IsIso.hom_inv_id, Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply total.hom_ext
        intro i r hir
        haveI := hφ i r hir
        have hψ : ψ i r hir = inv ((φ.f i).f r) := rfl
        rw [← Category.assoc, hg, Category.assoc, HomologicalComplex₂.ιTotal_map,
          ← Category.assoc, hψ, IsIso.inv_hom_id, Category.id_comp, Category.comp_id] }
  exact e.isIso_hom

end HomologicalComplex₂
