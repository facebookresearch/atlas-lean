/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Totalizing cellwise split bicomplex sequences

A short complex of bicomplexes that splits at each grid cell gives a degreewise split short
exact sequence of totals. On each total diagonal, the coproduct universal property assembles
the cell retractions and sections.

Existence of the three totals is sufficient for this construction. The cell splittings need
not commute with the bicomplex differentials.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v u₁ u₂ u₃

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I₁ : Type u₁} {I₂ : Type u₂} {I₃ : Type u₃}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₃ : ComplexShape I₃)
  [TotalComplexShape c₁ c₂ c₃] [DecidableEq I₃]

private theorem total_map_zero
    {K L : HomologicalComplex₂ C c₁ c₂} [K.HasTotal c₃] [L.HasTotal c₃] :
    total.map (0 : K ⟶ L) c₃ = 0 := by
  ext n
  apply total.hom_ext c₃
  intro i j h
  simp only [ιTotal_map, HomologicalComplex.zero_f, zero_comp, comp_zero]

variable (S : ShortComplex (HomologicalComplex₂ C c₁ c₂))
  [S.X₁.HasTotal c₃] [S.X₂.HasTotal c₃] [S.X₃.HasTotal c₃]

/-- The short complex of the three totals and their induced total maps. -/
def totalShortComplex : ShortComplex (HomologicalComplex C c₃) :=
  ShortComplex.mk (total.map S.f c₃) (total.map S.g c₃) (by
    rw [← total.map_comp, S.zero, total_map_zero])

variable (split : ∀ i : I₁, ∀ j : I₂,
    (S.map (eval (HomologicalComplex C c₂) c₁ i ⋙ eval C c₂ j)).Splitting)

include split

/-- The cell retractions and sections assemble along each total diagonal by the coproduct
universal property. -/
def totalShortComplexDegreeSplitting (n : I₃) :
    ((S.totalShortComplex c₃).map (eval C c₃ n)).Splitting where
  r := S.X₂.totalDesc (fun i j h => (split i j).r ≫ S.X₁.ιTotal c₃ i j n h)
  s := S.X₃.totalDesc (fun i j h => (split i j).s ≫ S.X₂.ιTotal c₃ i j n h)
  f_r := by
    apply total.hom_ext c₃
    intro i j h
    have hf := (split i j).f_r
    change (S.f.f i).f j ≫ (split i j).r = 𝟙 _ at hf
    calc
      _ = ((S.f.f i).f j ≫ (split i j).r) ≫ S.X₁.ιTotal c₃ i j n h := by
        simp only [assoc, ιTotal_map_assoc, ι_totalDesc]
      _ = S.X₁.ιTotal c₃ i j n h ≫ 𝟙 _ := by rw [hf, id_comp, comp_id]
  s_g := by
    apply total.hom_ext c₃
    intro i j h
    have hg := (split i j).s_g
    change (split i j).s ≫ (S.g.f i).f j = 𝟙 _ at hg
    calc
      _ = ((split i j).s ≫ (S.g.f i).f j) ≫ S.X₃.ιTotal c₃ i j n h := by
        simp only [assoc, ι_totalDesc_assoc, ιTotal_map]
      _ = S.X₃.ιTotal c₃ i j n h ≫ 𝟙 _ := by rw [hg, id_comp, comp_id]
  id := by
    apply total.hom_ext c₃
    intro i j h
    have hs := (split i j).id
    change (split i j).r ≫ (S.f.f i).f j + (S.g.f i).f j ≫ (split i j).s = 𝟙 _ at hs
    calc
      _ = ((split i j).r ≫ (S.f.f i).f j + (S.g.f i).f j ≫ (split i j).s) ≫
          S.X₂.ιTotal c₃ i j n h := by
        simp only [comp_add, add_comp, assoc, ι_totalDesc_assoc,
          ιTotal_map, ιTotal_map_assoc, ι_totalDesc]
      _ = S.X₂.ιTotal c₃ i j n h ≫ 𝟙 _ := by rw [hs, id_comp, comp_id]

/-- Cellwise splittings give a short exact sequence of totals. -/
theorem totalShortComplex_shortExact : (S.totalShortComplex c₃).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (S.totalShortComplexDegreeSplitting c₃ split n).shortExact

end CategoryTheory.ShortComplex
