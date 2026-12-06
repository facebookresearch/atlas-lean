/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientFamily
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Universal comparisons of coefficient rectangles

A square of actual coefficient transformations gives two cospans of
Ext-image cokernel families. Their maps to the common composite mixed family
are constructed from the given coefficient legs. Native pushout universality
then gives the source and target rectangle comparisons. No comparison of
quotients is an input: the required equalities follow from the actual
coefficient square and the already earned cospan composition laws.

The coefficients need not commute pairwise or be invertible. A subsequent
coefficient leg composes with the constructed comparison, with its two
component formulas determined by the source cospan.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G K H : C ⥤ D}
  [F.Additive] [G.Additive] [K.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (α : F ⟶ G) (τ : G ⟶ H) (σ : F ⟶ K) (β : K ⟶ H)
  (h : α ≫ τ = σ ≫ β)

private theorem fromLeft_transport {η η' : F ⟶ H} (he : η = η') (n : ℕ) :
    fromLeftFamily η n ≫ eqToHom (congrArg (fun a => mixedFamily a n) he) =
      fromLeftFamily η' n := by
  subst he
  simp only [eqToHom_refl, Category.comp_id]

private theorem fromRight_transport {η η' : F ⟶ H} (he : η = η') (n : ℕ) :
    fromRightFamily η n ≫ eqToHom (congrArg (fun a => mixedFamily a n) he) =
      fromRightFamily η' n := by
  subst he
  simp only [eqToHom_refl, Category.comp_id]

/-- The source cospan commutes because the actual coefficient composites agree. -/
theorem coefficientRectangle_source_condition (n : ℕ) :
    fromLeftFamily α n ≫ extendRightFamily α τ n =
      fromLeftFamily σ n ≫ extendRightFamily σ β n ≫
        eqToHom (congrArg (fun a => mixedFamily a n) h.symm) := by
  have hl := fromLeftFamily_extendRight α τ n
  have hr : fromLeftFamily σ n ≫ extendRightFamily σ β n ≫
      eqToHom (congrArg (fun a => mixedFamily a n) h.symm) = fromLeftFamily (α ≫ τ) n :=
    (Category.assoc (fromLeftFamily σ n) (extendRightFamily σ β n)
      (eqToHom (congrArg (fun a => mixedFamily a n) h.symm))).symm.trans
        ((congrArg (fun f => f ≫ eqToHom (congrArg (fun a => mixedFamily a n) h.symm))
          (fromLeftFamily_extendRight σ β n)).trans (fromLeft_transport h.symm n))
  exact hl.trans hr.symm

/-- The target cospan uses the same earned square, with the contravariant coefficient legs. -/
theorem coefficientRectangle_target_condition (n : ℕ) :
    fromRightFamily τ n ≫ extendLeftFamily α τ n =
      fromRightFamily β n ≫ extendLeftFamily σ β n ≫
        eqToHom (congrArg (fun a => mixedFamily a n) h.symm) := by
  have hl := fromRightFamily_extendLeft α τ n
  have hr : fromRightFamily β n ≫ extendLeftFamily σ β n ≫
      eqToHom (congrArg (fun a => mixedFamily a n) h.symm) = fromRightFamily (α ≫ τ) n :=
    (Category.assoc (fromRightFamily β n) (extendLeftFamily σ β n)
      (eqToHom (congrArg (fun a => mixedFamily a n) h.symm))).symm.trans
        ((congrArg (fun f => f ≫ eqToHom (congrArg (fun a => mixedFamily a n) h.symm))
          (fromRightFamily_extendLeft σ β n)).trans (fromRight_transport h.symm n))
  exact hl.trans hr.symm

/-- The source rectangle comparison is the native pushout descendant of its actual two quotient legs. -/
def sourceRectangleComparison (n : ℕ) :
    pushout (fromLeftFamily α n) (fromLeftFamily σ n) ⟶ mixedFamily (α ≫ τ) n :=
  pushout.desc (extendRightFamily α τ n)
    (extendRightFamily σ β n ≫ eqToHom (congrArg (fun a => mixedFamily a n) h.symm))
    (coefficientRectangle_source_condition α τ σ β h n)

/-- The target comparison is constructed from its actual two contravariant quotient legs. -/
def targetRectangleComparison (n : ℕ) :
    pushout (fromRightFamily τ n) (fromRightFamily β n) ⟶ mixedFamily (α ≫ τ) n :=
  pushout.desc (extendLeftFamily α τ n)
    (extendLeftFamily σ β n ≫ eqToHom (congrArg (fun a => mixedFamily a n) h.symm))
    (coefficientRectangle_target_condition α τ σ β h n)

/-- The first source route is the original right coefficient extension. -/
@[reassoc]
theorem sourceRectangleComparison_inl (n : ℕ) :
    pushout.inl _ _ ≫ sourceRectangleComparison α τ σ β h n = extendRightFamily α τ n :=
  pushout.inl_desc _ _ _

/-- The second source route uses the actual bottom coefficient composite and its earned equality transport. -/
@[reassoc]
theorem sourceRectangleComparison_inr (n : ℕ) :
    pushout.inr _ _ ≫ sourceRectangleComparison α τ σ β h n =
      extendRightFamily σ β n ≫ eqToHom (congrArg (fun a => mixedFamily a n) h.symm) :=
  pushout.inr_desc _ _ _

/-- The first target route is the original left coefficient extension. -/
@[reassoc]
theorem targetRectangleComparison_inl (n : ℕ) :
    pushout.inl _ _ ≫ targetRectangleComparison α τ σ β h n = extendLeftFamily α τ n :=
  pushout.inl_desc _ _ _

/-- Both target routes are fixed by the actual source-side coefficient square. -/
@[reassoc]
theorem targetRectangleComparison_inr (n : ℕ) :
    pushout.inr _ _ ≫ targetRectangleComparison α τ σ β h n =
      extendLeftFamily σ β n ≫ eqToHom (congrArg (fun a => mixedFamily a n) h.symm) :=
  pushout.inr_desc _ _ _

section SubsequentCoefficient

variable {T : C ⥤ D} [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T] (ω : H ⟶ T)

/-- The actual two-step descendant, first through the rectangle cospan and then through the next coefficient. -/
def sourceRectangleComposite (n : ℕ) :
    pushout (fromLeftFamily α n) (fromLeftFamily σ n) ⟶
      mixedFamily ((α ≫ τ) ≫ ω) n :=
  sourceRectangleComparison α τ σ β h n ≫ extendRightFamily (α ≫ τ) ω n

/-- The first two-step route is derived from the source cospan, not supplied as a comparison premise. -/
@[reassoc]
theorem sourceRectangleComposite_inl (n : ℕ) :
    pushout.inl _ _ ≫ sourceRectangleComposite α τ σ β h ω n =
      extendRightFamily α τ n ≫ extendRightFamily (α ≫ τ) ω n := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ extendRightFamily (α ≫ τ) ω n)
      (sourceRectangleComparison_inl α τ σ β h n))

/-- The other two-step route has the required coefficient-square transport explicitly between its legs. -/
@[reassoc]
theorem sourceRectangleComposite_inr (n : ℕ) :
    pushout.inr _ _ ≫ sourceRectangleComposite α τ σ β h ω n =
      extendRightFamily σ β n ≫ eqToHom (congrArg (fun a => mixedFamily a n) h.symm) ≫
        extendRightFamily (α ≫ τ) ω n := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ extendRightFamily (α ≫ τ) ω n)
      (sourceRectangleComparison_inr α τ σ β h n)).trans (Category.assoc _ _ _))

end SubsequentCoefficient

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
