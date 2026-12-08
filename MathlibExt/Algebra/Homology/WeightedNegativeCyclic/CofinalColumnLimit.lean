/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Cofinal limits of finite negative-cyclic columns

Let M be a negative-cyclic product model and let ι : ℕᵒᵖ → ℕᵒᵖ be initial.
Restricting its finite-column tower along ι retains the full product as its
inverse limit. The comparison has the finite projection of width ι(n) at
stage n, including every coefficient and mixed-differential component.

These projections determine cochain maps into the product model and maps
into each of its degree modules. The result uses categorical cofinality;
it imposes no homology stabilization or completed tensor isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnLimit

abbrev width (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) (n : ℕᵒᵖ) : ℕ := (ι.obj n).unop

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p) (ι : ℕᵒᵖ ⥤ ℕᵒᵖ)

abbrev tower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  ι ⋙ ColumnTower.tower M

def projectionCone : Cone (tower M ι) :=
  (ColumnTower.projectionCone M).whisker ι

@[simp]
theorem projectionCone_π (n : ℕᵒᵖ) :
    (projectionCone M ι).π.app n = FiniteColumns.projection M (width ι n) := rfl

variable [ι.Initial]

def isLimit : IsLimit (projectionCone M ι) :=
  (Functor.Initial.isLimitWhiskerEquiv ι (ColumnTower.projectionCone M)).symm
    (ColumnLimit.isLimit M)

def strictIso : M.complex ≅ limit (tower M ι) :=
  ColumnLimit.productLimitIso M ≪≫
    (Functor.Initial.limitIso ι (ColumnTower.tower M)).symm

@[reassoc (attr := simp)]
theorem strictIso_hom_π (n : ℕᵒᵖ) :
    (strictIso M ι).hom ≫ limit.π (tower M ι) n =
      FiniteColumns.projection M (width ι n) := by
  change ((ColumnLimit.productLimitIso M).hom ≫
    limit.pre (ColumnTower.tower M) ι) ≫ limit.π (tower M ι) n = _
  rw [Category.assoc, limit.pre_π, ColumnLimit.productLimitIso_hom_π]

@[reassoc (attr := simp)]
theorem strictIso_inv_projection (n : ℕᵒᵖ) :
    (strictIso M ι).inv ≫ FiniteColumns.projection M (width ι n) =
      limit.π (tower M ι) n := by
  apply (cancel_epi (strictIso M ι).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, strictIso_hom_π]

/-- Cofinal finite-column projections determine a cochain map into the full product. -/
theorem projection_hom_ext {X : CochainComplex (ModuleCat.{u} R) ℤ}
    {f g : X ⟶ M.complex}
    (h : ∀ n : ℕᵒᵖ, f ≫ FiniteColumns.projection M (width ι n) =
      g ≫ FiniteColumns.projection M (width ι n)) : f = g := by
  apply (isLimit M ι).hom_ext
  intro n
  exact h n

/-- The same projections determine maps into every degree module. -/
theorem projection_hom_ext_degree (q : ℤ) {X : ModuleCat.{u} R}
    {f g : X ⟶ M.complex.X q}
    (h : ∀ n : ℕᵒᵖ, f ≫ (FiniteColumns.projection M (width ι n)).f q =
      g ≫ (FiniteColumns.projection M (width ι n)).f q) : f = g := by
  let E := HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) q
  have hL := isLimitOfPreserves E (isLimit M ι)
  apply hL.hom_ext
  intro n
  exact h n

/-- A retained column has its original weight and degree coordinate. -/
@[reassoc]
theorem strictIso_coordinate (q : ℤ) (n : ℕᵒᵖ) (i : ℕ) (hi : i < width ι n) :
    (strictIso M ι).hom.f q ≫ (limit.π (tower M ι) n).f q ≫
        ModuleCat.ofHom (LinearMap.proj (⟨i, hi⟩ : Fin (width ι n))) =
      (M.termIso q).hom ≫ ModuleCat.ofHom (LinearMap.proj i) := by
  have h := congrArg (fun f => f.f q) (strictIso_hom_π M ι n)
  rw [HomologicalComplex.comp_f] at h
  rw [← Category.assoc, h]
  apply ModuleCat.hom_ext
  ext x
  rfl

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnLimit
