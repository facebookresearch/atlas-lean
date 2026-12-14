/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Totalization of a degreewise split sequence

The given component splittings pass through the actual diagonal coproducts
by their universal properties. The resulting sequence of total complexes is
short exact even though its degreewise sections need not be complex maps.
Only the three actual totals are required to exist.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w₁ w₂ w₁₂

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I₁ : Type w₁} {I₂ : Type w₂} {I₁₂ : Type w₁₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
  {K L M : HomologicalComplex₂ C c₁ c₂}
  [K.HasTotal c₁₂] [L.HasTotal c₁₂] [M.HasTotal c₁₂]
  (f : K ⟶ L) (g : L ⟶ M) (w : f ≫ g = 0)

/-- The component short complex retains the actual bicomplex maps. -/
abbrev bicomplexComponentShortComplex (i : I₁) (j : I₂) : ShortComplex C :=
  ShortComplex.mk ((f.f i).f j) ((g.f i).f j)
    (congrArg (fun h => (h.f i).f j) w)

/-- The actual maps of total complexes form a short complex. -/
def totalShortComplexOfCompositeZero : ShortComplex (HomologicalComplex C c₁₂) :=
  ShortComplex.mk (total.map f c₁₂) (total.map g c₁₂) (by
    apply HomologicalComplex.hom_ext
    intro n
    change (total.map f c₁₂).f n ≫ (total.map g c₁₂).f n = 0
    apply total.hom_ext c₁₂
    intro i j hij
    have hw : (f.f i).f j ≫ (g.f i).f j = 0 :=
      congrArg (fun h => (h.f i).f j) w
    rw [← Category.assoc, ιTotal_map, Category.assoc, ιTotal_map,
      ← Category.assoc, hw, zero_comp, comp_zero])

variable (σ : ∀ i j, (bicomplexComponentShortComplex f g w i j).Splitting)

/-- The diagonal coproduct of the component retractions, with its actual
coprojections. This is a morphism in one degree, not a supplied complex map. -/
def totalComponentRetraction (n : I₁₂) :
    (L.total c₁₂).X n ⟶ (K.total c₁₂).X n :=
  L.totalDesc (fun i j hij => (σ i j).r ≫ K.ιTotal c₁₂ i j n hij)

/-- The diagonal coproduct of the component sections. -/
def totalComponentSection (n : I₁₂) :
    (M.total c₁₂).X n ⟶ (L.total c₁₂).X n :=
  M.totalDesc (fun i j hij => (σ i j).s ≫ L.ιTotal c₁₂ i j n hij)

/-- The exact splitting of the actual evaluated total sequence. -/
def totalComponentSplitting (n : I₁₂) :
    ((totalShortComplexOfCompositeZero c₁₂ f g w).map
      (HomologicalComplex.eval C c₁₂ n)).Splitting where
  r := totalComponentRetraction c₁₂ f g w σ n
  s := totalComponentSection c₁₂ f g w σ n
  f_r := by
    apply total.hom_ext c₁₂
    intro i j hij
    change K.ιTotal c₁₂ i j n hij ≫
        ((total.map f c₁₂).f n ≫ totalComponentRetraction c₁₂ f g w σ n) =
      K.ιTotal c₁₂ i j n hij ≫ 𝟙 _
    dsimp only [totalComponentRetraction]
    rw [← Category.assoc, ιTotal_map, Category.assoc, ι_totalDesc,
      ← Category.assoc, (σ i j).f_r, Category.id_comp, Category.comp_id]
  s_g := by
    apply total.hom_ext c₁₂
    intro i j hij
    change M.ιTotal c₁₂ i j n hij ≫
        (totalComponentSection c₁₂ f g w σ n ≫ (total.map g c₁₂).f n) =
      M.ιTotal c₁₂ i j n hij ≫ 𝟙 _
    dsimp only [totalComponentSection]
    rw [← Category.assoc, ι_totalDesc, Category.assoc, ιTotal_map,
      ← Category.assoc, (σ i j).s_g, Category.id_comp, Category.comp_id]
  id := by
    apply total.hom_ext c₁₂
    intro i j hij
    change L.ιTotal c₁₂ i j n hij ≫
        (totalComponentRetraction c₁₂ f g w σ n ≫ (total.map f c₁₂).f n +
          (total.map g c₁₂).f n ≫ totalComponentSection c₁₂ f g w σ n) =
      L.ιTotal c₁₂ i j n hij ≫ 𝟙 _
    dsimp only [totalComponentRetraction, totalComponentSection]
    rw [comp_add]
    simp only [← Category.assoc, ι_totalDesc, ιTotal_map, Category.comp_id]
    rw [Category.assoc, ιTotal_map, Category.assoc, ι_totalDesc,
      ← Category.assoc, ← Category.assoc, ← add_comp, (σ i j).id, Category.id_comp]

include σ in
/-- Degreewise splitting makes the actual total sequence short exact.
This uses the native degreewise criterion in the category of complexes. -/
theorem totalShortComplex_shortExact_of_componentSplitting :
    (totalShortComplexOfCompositeZero c₁₂ f g w).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (totalComponentSplitting c₁₂ f g w σ n).shortExact)

end HomologicalComplex₂
