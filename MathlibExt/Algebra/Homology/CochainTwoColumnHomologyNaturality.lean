/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CochainTwoColumnMap
public import MathlibExt.Algebra.Homology.CochainTwoColumnHomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Tactic

/-!
# Naturality of the original two-column connecting map

A square of cochain maps acts on the index-translated lower column and on
the original band. These maps form a morphism of the actual short exact
sequences. Native homology-sequence naturality then transports their
connecting maps. The signed original representatives and cycles commute
with the same square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]
  {K L K' L' K'' L'' : CochainComplex C ℤ}
  (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
  (h : f ≫ b = a ≫ g)

/-- The actual lower-column map retains the original component in the predecessor degree. -/
def twoColumnLowerMap : twoColumnLower (L := L) ⟶ twoColumnLower (L := L') where
  f n := b.f (n - 1)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simpa only [twoColumnLower, CochainComplex.of_d, add_sub_cancel_right] using
      b.comm (i - 1) i

@[simp]
theorem twoColumnLowerMap_id :
    twoColumnLowerMap (𝟙 L) = 𝟙 (twoColumnLower (L := L)) := by
  ext n
  rfl

@[reassoc]
theorem twoColumnLowerMap_comp (b' : L' ⟶ L'') :
    twoColumnLowerMap (b ≫ b') = twoColumnLowerMap b ≫ twoColumnLowerMap b' := by
  ext n
  rfl

/-- The original lower-column inclusion is natural for the actual band square map. -/
@[reassoc]
theorem twoColumnInr_naturality :
    twoColumnLowerMap b ≫ twoColumnInr g = twoColumnInr f ≫ twoColumnBandMap f g a b h := by
  ext n
  apply biprod.hom_ext <;>
    simp [twoColumnLowerMap, twoColumnInr, twoColumnBandMap, Category.assoc]

/-- A square of actual cochain maps gives a map of the original two-column short complexes. -/
@[simps]
def twoColumnShortComplexMap : twoColumnShortComplex f ⟶ twoColumnShortComplex g where
  τ₁ := twoColumnLowerMap b
  τ₂ := twoColumnBandMap f g a b h
  τ₃ := a
  comm₁₂ := twoColumnInr_naturality f g a b h
  comm₂₃ := twoColumnBandMap_fst f g a b h

/-- The signed original boundary representative commutes with the square's cycle map. -/
@[reassoc]
theorem twoColumnBoundaryRepresentative_naturality (n : ℤ) :
    HomologicalComplex.cyclesMap a n ≫ twoColumnBoundaryRepresentative g n =
      twoColumnBoundaryRepresentative f n ≫ (twoColumnLowerMap b).f (n + 1) := by
  have hh := congrArg (fun k => k.f n) h
  simp only [HomologicalComplex.comp_f] at hh
  simp [twoColumnBoundaryRepresentative, twoColumnLowerMap, Category.assoc,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, hh]

/-- The actual signed lower-column cycle is natural for a square of cochain maps. -/
@[reassoc]
theorem twoColumnBoundaryCycle_naturality (n : ℤ) :
    HomologicalComplex.cyclesMap a n ≫ twoColumnBoundaryCycle g n =
      twoColumnBoundaryCycle f n ≫
        HomologicalComplex.cyclesMap (twoColumnLowerMap b) (n + 1) := by
  rw [← cancel_mono ((twoColumnLower (L := L')).iCycles (n + 1))]
  simpa only [Category.assoc, twoColumnBoundaryCycle,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i_assoc] using
      twoColumnBoundaryRepresentative_naturality f g a b h n

/-- Native connecting-map naturality for the actual two-column short exact diagrams. -/
@[reassoc]
theorem twoColumn_δ_naturality (n : ℤ) :
    HomologicalComplex.homologyMap a n ≫
        (twoColumnShortComplex_shortExact g).δ n (n + 1) (by rfl) =
      (twoColumnShortComplex_shortExact f).δ n (n + 1) (by rfl) ≫
        HomologicalComplex.homologyMap (twoColumnLowerMap b) (n + 1) := by
  exact (HomologicalComplex.HomologySequence.δ_naturality
    (twoColumnShortComplexMap f g a b h)
    (twoColumnShortComplex_shortExact f) (twoColumnShortComplex_shortExact g)
    n (n + 1) (by rfl)).symm

end CochainComplex
