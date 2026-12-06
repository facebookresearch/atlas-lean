/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedHomSnake

/-!
# Canonical mixed quotient and snake naturality

The native snake cokernel row is the actual mixed coefficient quotient row.
The identification follows from its three projection equations, so native
snake exactness earns exactness at the middle mixed quotient for a projective
source object. This does not assert monicity of the first quotient map.

A second coefficient transformation constructs a morphism of the native
snake inputs. Its kernel and cokernel maps are the native ones, and the
connecting-map equation is native snake naturality. The normalized boundary
is computed from actual source/target lifts, retaining the two Ext worlds.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {S : ShortComplex C} (hS : S.ShortExact) (X : C) [Projective X] (α : F ⟶ G)

@[reassoc]
theorem mixedHomSnakeFirstQuotientIso_projection :
    (mixedHomSnake hS X α).v₂₃.τ₁ ≫ (mixedHomSnakeFirstQuotientIso hS X α).hom =
      (mixedLiftedCofork α X S.X₁ 0).π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

@[reassoc]
theorem mixedHomSnakeMiddleQuotientIso_projection :
    (mixedHomSnake hS X α).v₂₃.τ₂ ≫ (mixedHomSnakeMiddleQuotientIso hS X α).hom =
      (mixedLiftedCofork α X S.X₂ 0).π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

@[reassoc]
theorem mixedHomSnakeLastQuotientIso_projection :
    (mixedHomSnake hS X α).v₂₃.τ₃ ≫ (mixedHomSnakeLastQuotientIso hS X α).hom =
      (mixedLiftedCofork α X S.X₃ 0).π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

private theorem first_quotient_square :
    (mixedHomSnake hS X α).L₃.f ≫ (mixedHomSnakeMiddleQuotientIso hS X α).hom =
      (mixedHomSnakeFirstQuotientIso hS X α).hom ≫
        AddCommGrpCat.uliftFunctor.map (covariantMixedMiddle α X S 0).f := by
  apply (cancel_epi (mixedHomSnake hS X α).v₂₃.τ₁).1
  calc
    _ = (mixedHomSnake hS X α).L₂.f ≫
        ((mixedHomSnake hS X α).v₂₃.τ₂ ≫ (mixedHomSnakeMiddleQuotientIso hS X α).hom) := by
      rw [← Category.assoc, (mixedHomSnake hS X α).v₂₃.comm₁₂, Category.assoc]
    _ = (mixedHomSnake hS X α).L₂.f ≫ (mixedLiftedCofork α X S.X₂ 0).π := by
      rw [mixedHomSnakeMiddleQuotientIso_projection]
    _ = (mixedLiftedCofork α X S.X₁ 0).π ≫
        AddCommGrpCat.uliftFunctor.map (covariantMixedMiddle α X S 0).f := by
      apply AddCommGrpCat.ext
      intro z
      apply ULift.ext
      change (z.down.comp (Ext.mk₀ (G.map S.f)) (add_zero 0) : MixedCokernel α X S.X₂ 0) =
        postFromSourceMixed α (X := X) (Ext.mk₀ S.f) (add_zero 0)
          (z.down : MixedCokernel α X S.X₁ 0)
      rw [postFromSourceMixed_mk, Ext.mapExactFunctor_mk₀]
    _ = _ := by rw [← mixedHomSnakeFirstQuotientIso_projection, Category.assoc]

private theorem last_quotient_square :
    (mixedHomSnake hS X α).L₃.g ≫ (mixedHomSnakeLastQuotientIso hS X α).hom =
      (mixedHomSnakeMiddleQuotientIso hS X α).hom ≫
        AddCommGrpCat.uliftFunctor.map (covariantMixedMiddle α X S 0).g := by
  apply (cancel_epi (mixedHomSnake hS X α).v₂₃.τ₂).1
  calc
    _ = (mixedHomSnake hS X α).L₂.g ≫
        ((mixedHomSnake hS X α).v₂₃.τ₃ ≫ (mixedHomSnakeLastQuotientIso hS X α).hom) := by
      rw [← Category.assoc, (mixedHomSnake hS X α).v₂₃.comm₂₃, Category.assoc]
    _ = (mixedHomSnake hS X α).L₂.g ≫ (mixedLiftedCofork α X S.X₃ 0).π := by
      rw [mixedHomSnakeLastQuotientIso_projection]
    _ = (mixedLiftedCofork α X S.X₂ 0).π ≫
        AddCommGrpCat.uliftFunctor.map (covariantMixedMiddle α X S 0).g := by
      apply AddCommGrpCat.ext
      intro z
      apply ULift.ext
      change (z.down.comp (Ext.mk₀ (G.map S.g)) (add_zero 0) : MixedCokernel α X S.X₃ 0) =
        postFromSourceMixed α (X := X) (Ext.mk₀ S.g) (add_zero 0)
          (z.down : MixedCokernel α X S.X₂ 0)
      rw [postFromSourceMixed_mk, Ext.mapExactFunctor_mk₀]
    _ = _ := by rw [← mixedHomSnakeMiddleQuotientIso_projection, Category.assoc]

/-- The whole native cokernel row is canonically the lifted mixed quotient complex. -/
def mixedHomSnakeQuotientIso : (mixedHomSnake hS X α).L₃ ≅
    (covariantMixedMiddle α X S 0).map AddCommGrpCat.uliftFunctor.{max eC eD, eD} :=
  ShortComplex.isoMk (mixedHomSnakeFirstQuotientIso hS X α)
    (mixedHomSnakeMiddleQuotientIso hS X α) (mixedHomSnakeLastQuotientIso hS X α)
    (first_quotient_square hS X α).symm (last_quotient_square hS X α).symm

/-- Source projectivity earns exactness at the middle degree-zero mixed quotient; no first-map monicity is asserted. -/
theorem covariantMixedMiddle_zero_exact : (covariantMixedMiddle α X S 0).Exact := by
  have h := ShortComplex.exact_of_iso (mixedHomSnakeQuotientIso hS X α)
    (mixedHomSnake hS X α).L₃_exact
  rw [ShortComplex.ab_exact_iff] at h ⊢
  intro z hz
  obtain ⟨a, ha⟩ := h (ULift.up z) (congrArg ULift.up hz)
  exact ⟨a.down, congrArg ULift.down ha⟩

/-- The normalized snake boundary is computed from the actual two lift equations in its source and target rows. -/
theorem mixedHomSnakeBoundary_lift {A : AddCommGrpCat.{max eC eD}}
    (x₃ : A ⟶ (mixedHomSnake hS X α).L₀.X₃)
    (x₂ : A ⟶ (mixedHomSnake hS X α).L₁.X₂)
    (x₁ : A ⟶ (mixedHomSnake hS X α).L₂.X₁)
    (h₂ : x₂ ≫ (mixedHomSnake hS X α).L₁.g = x₃ ≫ (mixedHomSnake hS X α).v₀₁.τ₃)
    (h₁ : x₁ ≫ (mixedHomSnake hS X α).L₂.f = x₂ ≫ (mixedHomSnake hS X α).v₁₂.τ₂) :
    x₃ ≫ mixedHomSnakeBoundary hS X α = x₁ ≫ (mixedLiftedCofork α X S.X₁ 0).π := by
  rw [mixedHomSnakeBoundary, ← Category.assoc, (mixedHomSnake hS X α).δ_eq x₃ x₂ x₁ h₂ h₁,
    Category.assoc, mixedHomSnakeFirstQuotientIso_projection]

/-- A second coefficient transformation maps the actual lower Hom rows. -/
def mixedHomTargetCoefficientMap (β : G ⟶ H) :
    (covariantHomComplex (F.obj X) (S.map G)).map
        AddCommGrpCat.uliftFunctor.{max eC eD, eD} ⟶
      (covariantHomComplex (F.obj X) (S.map H)).map
        AddCommGrpCat.uliftFunctor.{max eC eD, eD} where
  τ₁ := AddCommGrpCat.uliftFunctor.map
    (AddCommGrpCat.ofHom ((Ext.mk₀ (β.app S.X₁)).postcomp (F.obj X) (add_zero 0)))
  τ₂ := AddCommGrpCat.uliftFunctor.map
    (AddCommGrpCat.ofHom ((Ext.mk₀ (β.app S.X₂)).postcomp (F.obj X) (add_zero 0)))
  τ₃ := AddCommGrpCat.uliftFunctor.map
    (AddCommGrpCat.ofHom ((Ext.mk₀ (β.app S.X₃)).postcomp (F.obj X) (add_zero 0)))
  comm₁₂ := by
    apply AddCommGrpCat.ext
    intro z
    apply ULift.ext
    change (z.down.comp (Ext.mk₀ (β.app S.X₁)) (add_zero 0)).comp
        (Ext.mk₀ (H.map S.f)) (add_zero 0) =
      (z.down.comp (Ext.mk₀ (G.map S.f)) (add_zero 0)).comp
        (Ext.mk₀ (β.app S.X₂)) (add_zero 0)
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, β.naturality S.f]
  comm₂₃ := by
    apply AddCommGrpCat.ext
    intro z
    apply ULift.ext
    change (z.down.comp (Ext.mk₀ (β.app S.X₂)) (add_zero 0)).comp
        (Ext.mk₀ (H.map S.g)) (add_zero 0) =
      (z.down.comp (Ext.mk₀ (G.map S.g)) (add_zero 0)).comp
        (Ext.mk₀ (β.app S.X₃)) (add_zero 0)
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, β.naturality S.g]

private theorem source_row_coefficient_square (β : G ⟶ H) :
    mixedHomRowMap (S := S) X α ≫ mixedHomTargetCoefficientMap (F := F) (S := S) X β =
      mixedHomRowMap (S := S) X (α ≫ β) := by
  apply ShortComplex.Hom.ext
  all_goals
    apply AddCommGrpCat.ext
    intro z
    apply ULift.ext
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    rfl

/-- The second coefficient constructs a native snake-input morphism with native kernel and cokernel comparison maps. -/
def mixedHomSnakeCoefficientMap (β : G ⟶ H) :
    mixedHomSnake hS X α ⟶ mixedHomSnake hS X (α ≫ β) where
  f₀ := kernel.map (mixedHomRowMap (S := S) X α)
    (mixedHomRowMap (S := S) X (α ≫ β)) (𝟙 _)
    (mixedHomTargetCoefficientMap (F := F) (S := S) X β)
    (by simpa only [Category.id_comp] using source_row_coefficient_square X α β)
  f₁ := 𝟙 _
  f₂ := mixedHomTargetCoefficientMap (F := F) (S := S) X β
  f₃ := cokernel.map (mixedHomRowMap (S := S) X α)
    (mixedHomRowMap (S := S) X (α ≫ β)) (𝟙 _)
    (mixedHomTargetCoefficientMap (F := F) (S := S) X β)
    (by simpa only [Category.id_comp] using source_row_coefficient_square X α β)
  comm₀₁ := by simp only [kernel.map, kernel.lift_ι, Category.comp_id]
  comm₁₂ := by simpa only [Category.id_comp] using (source_row_coefficient_square X α β).symm
  comm₂₃ := by simp only [cokernel.map, cokernel.π_desc]

/-- Connecting naturality is the native snake equation for the coefficient-induced input morphism. -/
theorem mixedHomSnakeCoefficientMap_boundary (β : G ⟶ H) :
    (mixedHomSnake hS X α).δ ≫ (mixedHomSnakeCoefficientMap hS X α β).f₃.τ₁ =
      (mixedHomSnakeCoefficientMap hS X α β).f₀.τ₃ ≫ (mixedHomSnake hS X (α ≫ β)).δ :=
  ShortComplex.SnakeInput.naturality_δ (mixedHomSnakeCoefficientMap hS X α β)

/-- The native snake cokernel map is the existing actual right coefficient extension under the canonical quotient coordinates. -/
theorem mixedHomSnakeCoefficientMap_quotient (β : G ⟶ H) :
    (mixedHomSnakeCoefficientMap hS X α β).f₃.τ₁ ≫
        (mixedHomSnakeFirstQuotientIso hS X (α ≫ β)).hom =
      (mixedHomSnakeFirstQuotientIso hS X α).hom ≫
        AddCommGrpCat.uliftFunctor.map (AddCommGrpCat.ofHom (extendRight α β X S.X₁ 0)) := by
  apply (cancel_epi (mixedHomSnake hS X α).v₂₃.τ₁).1
  have hw := congrArg ShortComplex.Hom.τ₁
    (mixedHomSnakeCoefficientMap hS X α β).comm₂₃
  rw [ShortComplex.comp_τ₁] at hw
  calc
    _ = (mixedHomSnakeCoefficientMap hS X α β).f₂.τ₁ ≫
        ((mixedHomSnake hS X (α ≫ β)).v₂₃.τ₁ ≫
          (mixedHomSnakeFirstQuotientIso hS X (α ≫ β)).hom) := by
      rw [← Category.assoc, ← hw, Category.assoc]
    _ = (mixedHomSnakeCoefficientMap hS X α β).f₂.τ₁ ≫
        (mixedLiftedCofork (α ≫ β) X S.X₁ 0).π := by
      rw [mixedHomSnakeFirstQuotientIso_projection]
    _ = (mixedLiftedCofork α X S.X₁ 0).π ≫
        AddCommGrpCat.uliftFunctor.map (AddCommGrpCat.ofHom (extendRight α β X S.X₁ 0)) := by
      apply AddCommGrpCat.ext
      intro z
      rfl
    _ = _ := by rw [← mixedHomSnakeFirstQuotientIso_projection, Category.assoc]

/-- The normalized connecting map is natural for the actual coefficient extension, using the earned kernel map. -/
theorem mixedHomSnakeBoundary_coefficient_naturality (β : G ⟶ H) :
    mixedHomSnakeBoundary hS X α ≫
        AddCommGrpCat.uliftFunctor.map (AddCommGrpCat.ofHom (extendRight α β X S.X₁ 0)) =
      (mixedHomSnakeCoefficientMap hS X α β).f₀.τ₃ ≫
        mixedHomSnakeBoundary hS X (α ≫ β) := by
  rw [mixedHomSnakeBoundary, mixedHomSnakeBoundary, Category.assoc,
    ← mixedHomSnakeCoefficientMap_quotient, ← Category.assoc,
    mixedHomSnakeCoefficientMap_boundary, Category.assoc]

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
