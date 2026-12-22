/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnor
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Naturality of the original sequential cochain Milnor maps

An arbitrary morphism of inverse cochain towers induces the actual
product map and limit map. These form a morphism of the original Roos
short complexes. Native connecting-map naturality and the original
product-homology comparisons give a morphism of the canonical Milnor
short exact sequences. No compatibility of the chosen bonding sections
is needed: the sections establish short exactness, not the maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} [HasLimit T] [HasLimit U]

local instance sequentialMilnorNaturalityHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- The original product and limit maps form a morphism of the native
Roos short complexes. -/
def sequentialCochainRoosMap (α : T ⟶ U) :
    sequentialLimitShortComplex T ⟶ sequentialLimitShortComplex U where
  τ₁ := limMap α
  τ₂ := sequentialProductMap α
  τ₃ := sequentialProductMap α
  comm₁₂ := (sequentialLimitToProduct_naturality α).symm
  comm₂₃ := sequentialDifference_naturality α

variable
  (s : ∀ (k : ℕ) (i : ℤ), (T.obj (op k)).X i ⟶ (T.obj (op (k + 1))).X i)
  (hs : ∀ (k : ℕ) (i : ℤ),
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)
  (t : ∀ (k : ℕ) (i : ℤ), (U.obj (op k)).X i ⟶ (U.obj (op (k + 1))).X i)
  (ht : ∀ (k : ℕ) (i : ℤ),
    t k i ≫ (U.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

/-- The native cochain connecting maps preserve every arbitrary
original tower morphism. -/
@[reassoc]
theorem sequentialCochainConnecting_naturality (α : T ⟶ U) (n : ℤ) :
    homologyMap (sequentialProductMap α) (n - 1) ≫
        sequentialCochainConnecting U t ht n =
      sequentialCochainConnecting T s hs n ≫ homologyMap (limMap α) n := by
  simpa only [sequentialCochainConnecting, sequentialCochainRoosMap] using
    (HomologicalComplex.HomologySequence.δ_naturality
      (sequentialCochainRoosMap α)
      (sequentialCochainRoos_shortExact T s hs)
      (sequentialCochainRoos_shortExact U t ht)
      (n - 1) n (by change (n - 1) + 1 = n; omega)).symm

/-- The inverse product-homology comparison preserves the original
product map of a tower morphism. -/
@[reassoc]
theorem sequentialCochainProductHomologyIso_inv_naturality
    (α : T ⟶ U) (n : ℤ) :
    sequentialProductMap
        (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n)) ≫
        (sequentialCochainProductHomologyIso U n).inv =
      (sequentialCochainProductHomologyIso T n).inv ≫
        homologyMap (sequentialProductMap α) n := by
  apply (cancel_mono (sequentialCochainProductHomologyIso U n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialCochainProductHomologyIso_naturality, Iso.inv_hom_id_assoc]

/-- The first canonical Milnor map is natural for the actual lim¹ map
of the original homology towers. -/
@[reassoc]
theorem sequentialCochainMilnor_left_naturality (α : T ⟶ U) (n : ℤ) :
    sequentialLimOneMap
        (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1))) ≫
        (sequentialCochainMilnor U t ht n).f =
      (sequentialCochainMilnor T s hs n).f ≫ homologyMap (limMap α) n := by
  apply (cancel_epi (sequentialLimOneπ (sequentialCochainHomologyTower T (n - 1)))).1
  calc
    _ = sequentialProductMap
          (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1))) ≫
          (sequentialCochainProductHomologyIso U (n - 1)).inv ≫
          sequentialCochainConnecting U t ht n := by
      rw [← Category.assoc, sequentialLimOneπ_comp_map, Category.assoc,
        sequentialCochainMilnor_π_f]
    _ = (sequentialCochainProductHomologyIso T (n - 1)).inv ≫
          homologyMap (sequentialProductMap α) (n - 1) ≫
          sequentialCochainConnecting U t ht n := by
      rw [← Category.assoc, sequentialCochainProductHomologyIso_inv_naturality]
      simp only [Category.assoc]
    _ = (sequentialCochainProductHomologyIso T (n - 1)).inv ≫
          sequentialCochainConnecting T s hs n ≫ homologyMap (limMap α) n := by
      rw [sequentialCochainConnecting_naturality s hs t ht]
      simp only [Category.assoc]
    _ = _ := by rw [← Category.assoc, ← sequentialCochainMilnor_π_f]

/-- The last canonical Milnor map is natural for the actual map of
the original homology limits, as checked on all original limit legs. -/
@[reassoc]
theorem sequentialCochainMilnor_right_naturality (α : T ⟶ U) (n : ℤ) :
    homologyMap (limMap α) n ≫ (sequentialCochainMilnor U t ht n).g =
      (sequentialCochainMilnor T s hs n).g ≫
        limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n)) := by
  apply limit.hom_ext
  rintro ⟨k⟩
  simp only [Category.assoc, limMap_π,
    sequentialCochainMilnor_g_π, sequentialCochainMilnor_g_π_assoc,
    Functor.whiskerRight_app]
  rw [← homologyMap_comp, limMap_π, homologyMap_comp]

/-- The morphism of canonical native Milnor short exact sequences.
Its three components are the original lim¹ map, homology of the
original cochain-limit map, and the original homology-limit map. -/
def sequentialCochainMilnorMap (α : T ⟶ U) (n : ℤ) :
    sequentialCochainMilnor T s hs n ⟶ sequentialCochainMilnor U t ht n where
  τ₁ := sequentialLimOneMap
    (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1)))
  τ₂ := homologyMap (limMap α) n
  τ₃ := limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n))
  comm₁₂ := sequentialCochainMilnor_left_naturality s hs t ht α n
  comm₂₃ := sequentialCochainMilnor_right_naturality s hs t ht α n

/-- The first component of the Milnor morphism is the original lim¹ map. -/
@[simp]
theorem sequentialCochainMilnorMap_τ₁ (α : T ⟶ U) (n : ℤ) :
    (sequentialCochainMilnorMap s hs t ht α n).τ₁ =
      sequentialLimOneMap
        (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1))) := rfl

/-- The middle component is homology of the original cochain-limit map. -/
@[simp]
theorem sequentialCochainMilnorMap_τ₂ (α : T ⟶ U) (n : ℤ) :
    (sequentialCochainMilnorMap s hs t ht α n).τ₂ = homologyMap (limMap α) n := rfl

/-- The right component is the original homology-limit map. -/
@[simp]
theorem sequentialCochainMilnorMap_τ₃ (α : T ⟶ U) (n : ℤ) :
    (sequentialCochainMilnorMap s hs t ht α n).τ₃ =
      limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n)) := rfl

end HomologicalComplex
