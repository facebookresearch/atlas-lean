/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialCoefficient
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnecting
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Coefficients and the actual inverse-tower connecting morphism

An exact additive functor maps a short exact inverse system to its actual mapped
system. The native limit comparison and the actual first-derived comparison
commute with the connecting map constructed from the original product
differences. The proof applies the existing snake lift equation to the coefficient
images of its native pullback lifts. No product-preservation or chosen output
isomorphism is needed for this comparison equation.

The same equation is natural in morphisms of short exact systems and natural
transformations of coefficient functors. All coefficient categories and morphism
universes remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits.SequentialConnectingCoefficients

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ D)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The actual coefficient image of a short complex of inverse towers. -/
def mappedSystem (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex (ℕᵒᵖ ⥤ D) :=
  S.map (SequentialCoefficient.towerFunctor F)

/-- Exact coefficients preserve the short exact inverse-system hypothesis. -/
theorem mappedSystem_shortExact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (mappedSystem F S).ShortExact := by
  apply SequentialConnecting.shortExact_of_degreewise
  intro n
  change ((S.map ((evaluation ℕᵒᵖ C).obj (op n))).map F).ShortExact
  exact (hS.map_of_exact ((evaluation ℕᵒᵖ C).obj (op n))).map_of_exact F

/-- The native limit comparison, at the original coefficient tower. -/
abbrev limitMap (A : ℕᵒᵖ ⥤ C) : F.obj (limit A) ⟶ limit (A ⋙ F) :=
  limit.post A F

/-- The native limit comparison retains every actual limit projection. -/
@[reassoc]
theorem limitMap_projection (A : ℕᵒᵖ ⥤ C) (n : ℕᵒᵖ) :
    limitMap F A ≫ limit.π (A ⋙ F) n = F.map (limit.π A n) :=
  limit.post_π A F n

/-- The limit and product comparisons agree at the original limit inclusion. -/
@[reassoc]
theorem limitMap_toProduct (A : ℕᵒᵖ ⥤ C) :
    limitMap F A ≫ sequentialLimitToProduct (A ⋙ F) =
      F.map (sequentialLimitToProduct A) ≫
        piComparison F (fun n : ℕ => A.obj (op n)) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialLimitToProduct_π, limitMap_projection,
    Category.assoc, piComparison_comp_π, ← F.map_comp, sequentialLimitToProduct_π]

/-- The native limit comparison is natural in actual tower morphisms. -/
@[reassoc]
theorem limitMap_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    F.map (limMap a) ≫ limitMap F B =
      limitMap F A ≫ limMap (Functor.whiskerRight a F) := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limitMap_projection, ← F.map_comp, limMap_π,
    F.map_comp, Category.assoc, limMap_π, ← Category.assoc, limitMap_projection]; rfl

/-- Natural coefficient transformations preserve the actual limit comparison. -/
@[reassoc]
theorem limitMap_coefficient_naturality (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    α.app (limit A) ≫ limitMap G A =
      limitMap F A ≫ limMap (SequentialCoefficient.coefficientTowerMap A α) := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limitMap_projection, Category.assoc, limMap_π,
    ← Category.assoc, limitMap_projection]
  exact (α.naturality (limit.π A n)).symm

/-- A morphism of original systems maps by actual whiskering of its three maps. -/
def mappedSystemMap {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T) :
    mappedSystem F S ⟶ mappedSystem F T :=
  (SequentialCoefficient.towerFunctor F).mapShortComplex.map φ

@[simp]
theorem mappedSystemMap_τ₁ {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T) :
    (mappedSystemMap F φ).τ₁ = Functor.whiskerRight φ.τ₁ F := rfl

@[simp]
theorem mappedSystemMap_τ₂ {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T) :
    (mappedSystemMap F φ).τ₂ = Functor.whiskerRight φ.τ₂ F := rfl

@[simp]
theorem mappedSystemMap_τ₃ {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T) :
    (mappedSystemMap F φ).τ₃ = Functor.whiskerRight φ.τ₃ F := rfl

/-- Coefficient naturality of the original inverse-system connecting map.
The equation is computed from native snake pullback lifts. -/
@[reassoc]
theorem connecting_comparison (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    F.map (SequentialConnecting.connecting S hS) ≫
        SequentialCoefficient.comparison F S.X₁ =
      limitMap F S.X₃ ≫ SequentialConnecting.connecting (mappedSystem F S)
        (mappedSystem_shortExact F S hS) := by
  let s := SequentialConnecting.snakeInput S hS
  let x₃ := F.map (pullback.snd s.L₁.g s.v₀₁.τ₃) ≫ limitMap F S.X₃
  let x₂ := F.map (pullback.fst s.L₁.g s.v₀₁.τ₃) ≫
    piComparison F (fun n : ℕ => S.X₂.obj (op n))
  let x₁ := F.map s.φ₁ ≫ piComparison F (fun n : ℕ => S.X₁.obj (op n))
  have h₂ : x₂ ≫ sequentialProductMap (mappedSystem F S).g =
      x₃ ≫ sequentialLimitToProduct (mappedSystem F S).X₃ := by
    dsimp only [x₂, x₃]
    change (F.map (pullback.fst s.L₁.g s.v₀₁.τ₃) ≫
        piComparison F (fun n : ℕ => S.X₂.obj (op n))) ≫
          sequentialProductMap (Functor.whiskerRight S.g F) = _
    calc
      _ = F.map (pullback.fst s.L₁.g s.v₀₁.τ₃) ≫
          F.map (sequentialProductMap S.g) ≫
            piComparison F (fun n : ℕ => S.X₃.obj (op n)) := by
        rw [Category.assoc, ← sequentialProductMap_piComparison]
      _ = F.map (pullback.fst s.L₁.g s.v₀₁.τ₃ ≫ s.L₁.g) ≫
          piComparison F (fun n : ℕ => S.X₃.obj (op n)) := by
        rw [F.map_comp, Category.assoc]
      _ = F.map (pullback.snd s.L₁.g s.v₀₁.τ₃ ≫ s.v₀₁.τ₃) ≫
          piComparison F (fun n : ℕ => S.X₃.obj (op n)) := by
        rw [pullback.condition]
      _ = F.map (pullback.snd s.L₁.g s.v₀₁.τ₃) ≫
          F.map (sequentialLimitToProduct S.X₃) ≫
            piComparison F (fun n : ℕ => S.X₃.obj (op n)) := by
        rw [F.map_comp, Category.assoc]
      _ = _ := by rw [← limitMap_toProduct, Category.assoc]
  have h₁ : x₁ ≫ sequentialProductMap (mappedSystem F S).f =
      x₂ ≫ sequentialDifference (mappedSystem F S).X₂ := by
    dsimp only [x₁, x₂]
    change (F.map s.φ₁ ≫ piComparison F (fun n : ℕ => S.X₁.obj (op n))) ≫
        sequentialProductMap (Functor.whiskerRight S.f F) = _
    calc
      _ = F.map s.φ₁ ≫ F.map (sequentialProductMap S.f) ≫
          piComparison F (fun n : ℕ => S.X₂.obj (op n)) := by
        rw [Category.assoc, ← sequentialProductMap_piComparison]
      _ = F.map (s.φ₁ ≫ s.L₂.f) ≫
          piComparison F (fun n : ℕ => S.X₂.obj (op n)) := by
        rw [F.map_comp, Category.assoc]
      _ = F.map s.φ₂ ≫ piComparison F (fun n : ℕ => S.X₂.obj (op n)) := by
        rw [s.φ₁_L₂_f]
      _ = F.map (pullback.fst s.L₁.g s.v₀₁.τ₃) ≫
          F.map (sequentialDifference S.X₂) ≫
            piComparison F (fun n : ℕ => S.X₂.obj (op n)) := by
        change F.map (pullback.fst s.L₁.g s.v₀₁.τ₃ ≫ sequentialDifference S.X₂) ≫ _ = _
        rw [F.map_comp, Category.assoc]
      _ = _ := by rw [sequentialDifference_piComparison, Category.assoc]
  have hδ := SequentialConnecting.connecting_eq_of_product_lifts
    (mappedSystem F S) (mappedSystem_shortExact F S hS) x₃ x₂ x₁ h₂ h₁
  apply (cancel_epi (F.map (pullback.snd s.L₁.g s.v₀₁.τ₃))).1
  calc
    _ = F.map (pullback.snd s.L₁.g s.v₀₁.τ₃ ≫ s.δ) ≫
        SequentialCoefficient.comparison F S.X₁ := by
      rw [← Category.assoc, ← F.map_comp]
    _ = F.map (s.φ₁ ≫ sequentialRightDerivedOneπ S.X₁) ≫
        SequentialCoefficient.comparison F S.X₁ := by
      rw [s.snd_δ]
    _ = F.map s.φ₁ ≫ F.map (sequentialRightDerivedOneπ S.X₁) ≫
        SequentialCoefficient.comparison F S.X₁ := by rw [F.map_comp, Category.assoc]
    _ = x₁ ≫ sequentialRightDerivedOneπ (mappedSystem F S).X₁ := by
      rw [SequentialCoefficient.comparison_projection]; rfl
    _ = x₃ ≫ SequentialConnecting.connecting (mappedSystem F S)
        (mappedSystem_shortExact F S hS) := hδ.symm
    _ = _ := by dsimp only [x₃]; rw [Category.assoc]

/-- Naturality for compatible short exact systems after coefficient transport. -/
@[reassoc]
theorem connecting_mapped_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    SequentialConnecting.connecting (mappedSystem F S) (mappedSystem_shortExact F S hS) ≫
        SequentialCoefficient.derivedOne.map (Functor.whiskerRight φ.τ₁ F) =
      limMap (Functor.whiskerRight φ.τ₃ F) ≫
        SequentialConnecting.connecting (mappedSystem F T) (mappedSystem_shortExact F T hT) :=
  SequentialConnecting.connecting_naturality (mappedSystemMap F φ)
    (mappedSystem_shortExact F S hS) (mappedSystem_shortExact F T hT)

/-- Mapping the original system naturality and then comparing coefficients gives
the same connecting square as the actual mapped systems. -/
@[reassoc]
theorem connecting_sequence_and_coefficient {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    F.map (SequentialConnecting.connecting S hS) ≫
        F.map (SequentialCoefficient.derivedOne.map φ.τ₁) ≫
        SequentialCoefficient.comparison F T.X₁ =
      limitMap F S.X₃ ≫ limMap (Functor.whiskerRight φ.τ₃ F) ≫
        SequentialConnecting.connecting (mappedSystem F T) (mappedSystem_shortExact F T hT) := by
  calc
    _ = F.map (SequentialConnecting.connecting S hS ≫
        SequentialCoefficient.derivedOne.map φ.τ₁) ≫
        SequentialCoefficient.comparison F T.X₁ := by
      rw [← Category.assoc, ← F.map_comp]
    _ = F.map (limMap φ.τ₃ ≫ SequentialConnecting.connecting T hT) ≫
        SequentialCoefficient.comparison F T.X₁ := by
      rw [SequentialConnecting.connecting_naturality]
    _ = F.map (limMap φ.τ₃) ≫ F.map (SequentialConnecting.connecting T hT) ≫
        SequentialCoefficient.comparison F T.X₁ := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (limMap φ.τ₃) ≫ limitMap F T.X₃ ≫
        SequentialConnecting.connecting (mappedSystem F T) (mappedSystem_shortExact F T hT) := by
      rw [connecting_comparison]
    _ = _ := by rw [limitMap_naturality_assoc]

/-- A natural coefficient transformation maps the three actual coefficient rows. -/
def coefficientSystemMap (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    mappedSystem F S ⟶ mappedSystem G S where
  τ₁ := SequentialCoefficient.coefficientTowerMap S.X₁ α
  τ₂ := SequentialCoefficient.coefficientTowerMap S.X₂ α
  τ₃ := SequentialCoefficient.coefficientTowerMap S.X₃ α
  comm₁₂ := by
    ext n
    exact (α.naturality (S.f.app n)).symm
  comm₂₃ := by
    ext n
    exact (α.naturality (S.g.app n)).symm

/-- Connecting maps are natural for the actual natural coefficient-system map. -/
@[reassoc]
theorem connecting_coefficient_transformation (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    SequentialConnecting.connecting (mappedSystem F S) (mappedSystem_shortExact F S hS) ≫
        SequentialCoefficient.derivedOne.map (SequentialCoefficient.coefficientTowerMap S.X₁ α) =
      limMap (SequentialCoefficient.coefficientTowerMap S.X₃ α) ≫
        SequentialConnecting.connecting (mappedSystem G S) (mappedSystem_shortExact G S hS) :=
  SequentialConnecting.connecting_naturality (coefficientSystemMap F G α S)
    (mappedSystem_shortExact F S hS) (mappedSystem_shortExact G S hS)

/-- The coefficient-transformation square at the original source connecting map. -/
@[reassoc]
theorem connecting_original_coefficient_transformation (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    F.map (SequentialConnecting.connecting S hS) ≫ SequentialCoefficient.comparison F S.X₁ ≫
        SequentialCoefficient.derivedOne.map (SequentialCoefficient.coefficientTowerMap S.X₁ α) =
      α.app (limit S.X₃) ≫ limitMap G S.X₃ ≫
        SequentialConnecting.connecting (mappedSystem G S) (mappedSystem_shortExact G S hS) := by
  rw [Category.assoc, ← SequentialCoefficient.comparison_coefficient_naturality,
    ← Category.assoc, α.naturality, Category.assoc, connecting_comparison_assoc]

/-- The actual connecting class vanishes after mapping the preceding limit map. -/
theorem mapped_limitMap_connecting_zero (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    limMap (Functor.whiskerRight S.g F) ≫
      SequentialConnecting.connecting (mappedSystem F S) (mappedSystem_shortExact F S hS) = 0 :=
  SequentialConnecting.limitMap_connecting_zero (mappedSystem F S) (mappedSystem_shortExact F S hS)

/-- The coefficient-comparison image of a lifted original limit class is zero. -/
theorem mapped_lift_connecting_zero (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    F.map (limMap S.g) ≫ F.map (SequentialConnecting.connecting S hS) ≫
      SequentialCoefficient.comparison F S.X₁ = 0 := by
  rw [← Category.assoc, ← F.map_comp, SequentialConnecting.limitMap_connecting_zero, F.map_zero,
    CategoryTheory.Limits.zero_comp]

end CategoryTheory.Limits.SequentialConnectingCoefficients
