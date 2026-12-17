/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorCoefficient
public import MathlibExt.Algebra.Homology.SequentialCochainMilnorCommonModel

/-!
# Additivity of original Milnor coefficient maps

The original coefficient transformation acts additively on the mapped
tower and its actual inverse limit. The middle Milnor map therefore
preserves sums. The monic canonical left inclusion determines additivity
on the raw lim-one term, and original right limit projections determine
the final component. The same laws hold on a common original limit point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite CategoryTheory.Preadditive

namespace HomologicalComplex

universe uC vC uD vD
variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance additiveMilnorLimits : HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ) :=
  ⟨fun U => hasLimit_of_sequential_product_and_kernel U⟩

local instance additiveMilnorHomologyLimits : HasLimitsOfShape ℕᵒᵖ D :=
  ⟨fun U => hasLimit_of_sequential_product_and_kernel U⟩

/-- The original mapped coefficient tower preserves addition of transformations. -/
theorem sequentialCochainCoefficientTowerMap_add (α β : F ⟶ G) :
    sequentialCochainCoefficientTowerMap T (α + β) =
      sequentialCochainCoefficientTowerMap T α + sequentialCochainCoefficientTowerMap T β := by
  ext k i
  rfl

/-- The original mapped inverse limit preserves addition, as read on every original leg. -/
theorem sequentialCochainCoefficientLimitMap_add (α β : F ⟶ G) :
    limMap (sequentialCochainCoefficientTowerMap T (α + β)) =
      limMap (sequentialCochainCoefficientTowerMap T α) +
        limMap (sequentialCochainCoefficientTowerMap T β) := by
  apply limit.hom_ext
  intro k
  rw [add_comp, limMap_π, limMap_π, limMap_π,
    sequentialCochainCoefficientTowerMap_add]
  exact CategoryTheory.Preadditive.comp_add _ _ _ _ _ _

variable
  (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
  (hs : ∀ k : ℕ, ∀ i : ℤ,
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

/-- The actual canonical Milnor middle component preserves addition of coefficients. -/
theorem sequentialCochainMilnorCoefficientMap_middle_add (α β : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs (α + β) n).τ₂ =
      (sequentialCochainMilnorCoefficientMap T s hs α n).τ₂ +
        (sequentialCochainMilnorCoefficientMap T s hs β n).τ₂ := by
  simp only [sequentialCochainMilnorCoefficientMap_τ₂,
    sequentialCochainCoefficientLimitMap_add, homologyMap_add]

/-- The raw lim-one coefficient component preserves sums by its original monic inclusion. -/
theorem sequentialCochainMilnorCoefficientMap_left_add (α β : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs (α + β) n).τ₁ =
      (sequentialCochainMilnorCoefficientMap T s hs α n).τ₁ +
        (sequentialCochainMilnorCoefficientMap T s hs β n).τ₁ := by
  haveI : Mono (sequentialCochainCoefficientMilnor T s hs G n).f :=
    (sequentialCochainCoefficientMilnor_shortExact T s hs G n).mono_f
  apply (cancel_mono (sequentialCochainCoefficientMilnor T s hs G n).f).1
  rw [add_comp, sequentialCochainMilnorCoefficientMap_left,
    sequentialCochainMilnorCoefficientMap_left, sequentialCochainMilnorCoefficientMap_left,
    sequentialCochainMilnorCoefficientMap_middle_add, comp_add]

/-- The last canonical Milnor component preserves coefficient sums by its original epi reader. -/
theorem sequentialCochainMilnorCoefficientMap_right_add (α β : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCoefficientMap T s hs (α + β) n).τ₃ =
      (sequentialCochainMilnorCoefficientMap T s hs α n).τ₃ +
        (sequentialCochainMilnorCoefficientMap T s hs β n).τ₃ := by
  haveI : Epi (sequentialCochainCoefficientMilnor T s hs F n).g :=
    (sequentialCochainCoefficientMilnor_shortExact T s hs F n).epi_g
  apply (cancel_epi (sequentialCochainCoefficientMilnor T s hs F n).g).1
  rw [comp_add, ← sequentialCochainMilnorCoefficientMap_right,
    ← sequentialCochainMilnorCoefficientMap_right, ← sequentialCochainMilnorCoefficientMap_right,
    sequentialCochainMilnorCoefficientMap_middle_add, add_comp]

/-- The complete canonical coefficient morphism preserves sums. -/
theorem sequentialCochainMilnorCoefficientMap_add (α β : F ⟶ G) (n : ℤ) :
    sequentialCochainMilnorCoefficientMap T s hs (α + β) n =
      sequentialCochainMilnorCoefficientMap T s hs α n +
        sequentialCochainMilnorCoefficientMap T s hs β n := by
  apply ShortComplex.hom_ext
  · exact sequentialCochainMilnorCoefficientMap_left_add T s hs α β n
  · exact sequentialCochainMilnorCoefficientMap_middle_add T s hs α β n
  · exact sequentialCochainMilnorCoefficientMap_right_add T s hs α β n

/-- The coefficient functor to canonical Milnor short complexes is additive. -/
instance sequentialCochainMilnorCoefficientFunctor_additive (n : ℤ) :
    (sequentialCochainMilnorCoefficientFunctor (D := D) T s hs n).Additive where
  map_add α β := sequentialCochainMilnorCoefficientMap_add T s hs α.hom β.hom n

end HomologicalComplex
