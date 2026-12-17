/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorNaturality
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic

/-!
# Original coefficient maps of native sequential cochain Milnor sequences

An additive coefficient functor maps the original tower and its
degreewise bonding sections. A coefficient transformation gives the
actual degreewise tower transformation, hence the original native Milnor
sequence map. Its components are the canonical raw derived-limit,
homology-of-limit and limit-of-homology maps.

The target category has exact countable products, as required by the
canonical Milnor construction. No preservation of products by the
coefficient functor is needed to construct these mapped-tower sequences.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- The original tower is mapped degreewise by the original coefficient functor. -/
abbrev sequentialCochainCoefficientTower (F : C ⥤ D) [F.Additive] :
    ℕᵒᵖ ⥤ CochainComplex D ℤ := T ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The original bonding section is mapped by the actual coefficient functor. -/
def sequentialCochainCoefficientSection (F : C ⥤ D) [F.Additive]
    (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
    (k : ℕ) (i : ℤ) :
    ((sequentialCochainCoefficientTower T F).obj (op k)).X i ⟶
      ((sequentialCochainCoefficientTower T F).obj (op (k+1))).X i := F.map (s k i)

/-- The original section identity is preserved by the actual degreewise functor. -/
theorem sequentialCochainCoefficientSection_right_inverse
    (F : C ⥤ D) [F.Additive]
    (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
    (hs : ∀ k : ℕ, ∀ i : ℤ,
      s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)
    (k : ℕ) (i : ℤ) :
    sequentialCochainCoefficientSection T F s k i ≫
        ((sequentialCochainCoefficientTower T F).map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _ := by
  change F.map (s k i) ≫ F.map ((T.map (homOfLE (Nat.le_succ k)).op).f i) = 𝟙 _
  rw [← F.map_comp, hs, F.map_id]

/-- The original coefficient transformation acts on the actual mapped tower. -/
def sequentialCochainCoefficientTowerMap (α : F ⟶ G) :
    sequentialCochainCoefficientTower T F ⟶ sequentialCochainCoefficientTower T G :=
  Functor.whiskerLeft T (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))

/-- The actual tower coefficient map retains the original transformation in each degree. -/
@[simp]
theorem sequentialCochainCoefficientTowerMap_app_f
    (α : F ⟶ G) (k : ℕ) (i : ℤ) :
    ((sequentialCochainCoefficientTowerMap T α).app (op k)).f i =
      α.app ((T.obj (op k)).X i) := rfl

/-- Mapping the identity coefficient transformation retains the actual identity tower map. -/
@[simp]
theorem sequentialCochainCoefficientTowerMap_id :
    sequentialCochainCoefficientTowerMap T (𝟙 F) = 𝟙 _ := by
  ext k i
  rfl

/-- Successive coefficient transformations compose on the original cochain terms. -/
theorem sequentialCochainCoefficientTowerMap_comp
    {H : C ⥤ D} [H.Additive] (α : F ⟶ G) (β : G ⟶ H) :
    sequentialCochainCoefficientTowerMap T (α ≫ β) =
      sequentialCochainCoefficientTowerMap T α ≫
        sequentialCochainCoefficientTowerMap T β := by
  ext k i
  rfl

/-- The tower construction is functorial in bundled additive coefficients. -/
def sequentialCochainCoefficientTowerFunctor :
    (C ⥤+ D) ⥤ (ℕᵒᵖ ⥤ CochainComplex D ℤ) where
  obj F := sequentialCochainCoefficientTower T F.obj
  map α := sequentialCochainCoefficientTowerMap T α.hom
  map_id _ := sequentialCochainCoefficientTowerMap_id T
  map_comp α β := sequentialCochainCoefficientTowerMap_comp T α.hom β.hom

section Milnor

variable [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D]
  (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
  (hs : ∀ k : ℕ, ∀ i : ℤ,
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

local instance coefficientMilnorLimits : HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ) :=
  ⟨fun U => hasLimit_of_sequential_product_and_kernel U⟩

local instance coefficientMilnorHomologyLimits : HasLimitsOfShape ℕᵒᵖ D :=
  ⟨fun U => hasLimit_of_sequential_product_and_kernel U⟩

/-- The original mapped tower and mapped sections give the actual canonical Milnor sequence. -/
abbrev sequentialCochainCoefficientMilnor (F : C ⥤ D) [F.Additive] (n : ℤ) : ShortComplex D :=
  sequentialCochainMilnor (sequentialCochainCoefficientTower T F)
    (sequentialCochainCoefficientSection T F s)
    (sequentialCochainCoefficientSection_right_inverse T F s hs) n

/-- The actual coefficient transformation gives the canonical native Milnor sequence map. -/
def sequentialCochainMilnorCoefficientMap (α : F ⟶ G) (n : ℤ) :
    sequentialCochainCoefficientMilnor T s hs F n ⟶
      sequentialCochainCoefficientMilnor T s hs G n :=
  sequentialCochainMilnorMap
    (sequentialCochainCoefficientSection T F s)
    (sequentialCochainCoefficientSection_right_inverse T F s hs)
    (sequentialCochainCoefficientSection T G s)
    (sequentialCochainCoefficientSection_right_inverse T G s hs)
    (sequentialCochainCoefficientTowerMap T α) n

/-- The left coefficient component is the actual raw derived-limit map of the mapped Hom tower. -/
@[simp]
theorem sequentialCochainMilnorCoefficientMap_τ₁ (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs α n).τ₁ =
      sequentialLimOneMap (Functor.whiskerRight (sequentialCochainCoefficientTowerMap T α)
        (homologyFunctor D (ComplexShape.up ℤ) (n-1))) := rfl

/-- The middle coefficient component is the actual homology map of the mapped tower limit. -/
@[simp]
theorem sequentialCochainMilnorCoefficientMap_τ₂ (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs α n).τ₂ =
      homologyMap (limMap (sequentialCochainCoefficientTowerMap T α)) n := rfl

/-- The right coefficient component is the actual limit map of the mapped homology tower. -/
@[simp]
theorem sequentialCochainMilnorCoefficientMap_τ₃ (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs α n).τ₃ =
      limMap (Functor.whiskerRight (sequentialCochainCoefficientTowerMap T α)
        (homologyFunctor D (ComplexShape.up ℤ) n)) := rfl

/-- The actual coefficient map preserves the original canonical left Milnor arrow. -/
@[reassoc]
theorem sequentialCochainMilnorCoefficientMap_left (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs α n).τ₁ ≫
        (sequentialCochainCoefficientMilnor T s hs G n).f =
      (sequentialCochainCoefficientMilnor T s hs F n).f ≫
        (sequentialCochainMilnorCoefficientMap T s hs α n).τ₂ :=
  (sequentialCochainMilnorCoefficientMap T s hs α n).comm₁₂

/-- The actual coefficient map preserves the original canonical right Milnor arrow. -/
@[reassoc]
theorem sequentialCochainMilnorCoefficientMap_right (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs α n).τ₂ ≫
        (sequentialCochainCoefficientMilnor T s hs G n).g =
      (sequentialCochainCoefficientMilnor T s hs F n).g ≫
        (sequentialCochainMilnorCoefficientMap T s hs α n).τ₃ :=
  (sequentialCochainMilnorCoefficientMap T s hs α n).comm₂₃

/-- The original mapped sections earn short exactness of the coefficient Milnor sequence. -/
theorem sequentialCochainCoefficientMilnor_shortExact
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (sequentialCochainCoefficientMilnor T s hs F n).ShortExact :=
  sequentialCochainMilnor_shortExact _ _ _ _

/-- The canonical Milnor coefficient map preserves the identity transformation. -/
@[simp]
theorem sequentialCochainMilnorCoefficientMap_id (n : ℤ) :
    sequentialCochainMilnorCoefficientMap T s hs (𝟙 F) n = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · simp [sequentialCochainMilnorCoefficientMap_τ₁]
  · simp [sequentialCochainMilnorCoefficientMap_τ₂]
  · simp [sequentialCochainMilnorCoefficientMap_τ₃]

/-- The three original Milnor components compose under successive coefficient maps. -/
theorem sequentialCochainMilnorCoefficientMap_comp
    {H : C ⥤ D} [H.Additive] (α : F ⟶ G) (β : G ⟶ H) (n : ℤ) :
    sequentialCochainMilnorCoefficientMap T s hs (α ≫ β) n =
      sequentialCochainMilnorCoefficientMap T s hs α n ≫
        sequentialCochainMilnorCoefficientMap T s hs β n := by
  apply ShortComplex.hom_ext
  · simp only [sequentialCochainMilnorCoefficientMap_τ₁, ShortComplex.comp_τ₁,
      sequentialCochainCoefficientTowerMap_comp, Functor.whiskerRight_comp,
      sequentialLimOneMap_comp]
  · simp only [sequentialCochainMilnorCoefficientMap_τ₂, ShortComplex.comp_τ₂,
      sequentialCochainCoefficientTowerMap_comp, lim.map_comp, homologyMap_comp]
  · simp only [sequentialCochainMilnorCoefficientMap_τ₃, ShortComplex.comp_τ₃,
      sequentialCochainCoefficientTowerMap_comp, Functor.whiskerRight_comp,
      ← lim.map_comp]

/-- Additive coefficients form an actual functor to canonical Milnor short complexes. -/
def sequentialCochainMilnorCoefficientFunctor (n : ℤ) :
    (C ⥤+ D) ⥤ ShortComplex D where
  obj F := sequentialCochainCoefficientMilnor T s hs F.obj n
  map α := sequentialCochainMilnorCoefficientMap T s hs α.hom n
  map_id _ := sequentialCochainMilnorCoefficientMap_id T s hs n
  map_comp α β := sequentialCochainMilnorCoefficientMap_comp T s hs α.hom β.hom n

end Milnor

end HomologicalComplex
