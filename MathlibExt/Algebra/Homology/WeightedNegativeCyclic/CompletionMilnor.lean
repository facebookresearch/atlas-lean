/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.HomotopyCompletion

/-!
# The actual negative-cyclic completion Milnor sequence

The native Milnor sequence of the finite-column tower transports through
the strict product-limit comparison. Its middle term is the homology of
the original full negative product. The earned completion homology
isomorphism gives the corresponding sequence for the actual shifted-cone
homotopy limit. Both sequences keep the concrete lim¹ term and the original
finite homology projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionMilnor

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p)

/-- The preceding finite-column homology tower, with its actual maps. -/
abbrev precedingTower (n : ℤ) :=
  sequentialHomologyTower (ColumnTower.tower M) (n - 1)

/-- The actual current-degree finite-column homology tower. -/
abbrev currentTower (n : ℤ) :=
  sequentialHomologyTower (ColumnTower.tower M) n

/-- Native homology of the strict product-limit comparison. -/
def productHomologyIso (n : ℤ) :
    M.complex.homology n ≅ (limit (ColumnTower.tower M)).homology n :=
  homologyMapIso (ColumnLimit.productLimitIso M) n

/-- The original lim¹ injection, transported to the actual negative product homology. -/
def injection (n : ℤ) :
    sequentialLimOne (precedingTower M n) ⟶ M.complex.homology n :=
  sequentialMilnorInjection (ColumnTower.tower M) (ColumnDifference.difference_epi M)
    (n - 1) n (by omega) ≫ (productHomologyIso M n).inv

/-- The canonical edge from negative-product homology to the limit of finite homology. -/
def edge (n : ℤ) :
    M.complex.homology n ⟶ limit (currentTower M n) :=
  (productHomologyIso M n).hom ≫
    sequentialMilnorEdge (ColumnTower.tower M) (ColumnDifference.difference_epi M)
      (n - 1) n (by omega)

private theorem injection_edge (n : ℤ) : injection M n ≫ edge M n = 0 := by
  simp only [injection, edge, Category.assoc, Iso.inv_hom_id_assoc]
  exact sequentialMilnorInjection_comp_edge (ColumnTower.tower M)
    (ColumnDifference.difference_epi M) (n - 1) n (by omega)

/-- The actual negative-product Milnor short complex retains lim¹. -/
def sequence (n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (injection M n) (edge M n) (injection_edge M n)

/-- The comparison uses only the computed strict product homology isomorphism. -/
def sequenceIso (n : ℤ) :
    sequence M n ≅ sequentialMilnorShortComplex (ColumnTower.tower M)
      (ColumnDifference.difference_epi M) (n - 1) n (by omega) :=
  ShortComplex.isoMk (Iso.refl _) (productHomologyIso M n) (Iso.refl _)
    (by simp [sequence, injection])
    (by simp [sequence, edge])

/-- Exactness is the native Milnor theorem for the actual truncation difference. -/
theorem sequence_shortExact (n : ℤ) : (sequence M n).ShortExact :=
  ShortComplex.shortExact_of_iso (sequenceIso M n)
    (sequentialMilnorShortComplex_shortExact (ColumnTower.tower M)
      (ColumnDifference.difference_epi M) (n - 1) n (by omega))

/-- Each edge component is the homology map of the original finite-column quotient. -/
@[reassoc]
theorem edge_projection (n : ℤ) (k : ℕ) :
    edge M n ≫ limit.π (currentTower M n) (op k) =
      homologyMap (FiniteColumns.projection M k) n := by
  simp only [edge, Category.assoc]
  rw [sequentialMilnorEdge_π, productHomologyIso, homologyMapIso_hom,
    ← homologyMap_comp, ColumnLimit.productLimitIso_hom_π]
  rfl

/-- The actual shifted-cone homotopy limit has the same lim¹ injection. -/
def holimInjection (n : ℤ) :
    sequentialLimOne (precedingTower M n) ⟶ (HomotopyCompletion.holim M).homology n :=
  injection M n ≫ (HomotopyCompletion.homologyIso M n).hom

/-- The holim edge is the inverse earned comparison followed by the original edge. -/
def holimEdge (n : ℤ) :
    (HomotopyCompletion.holim M).homology n ⟶ limit (currentTower M n) :=
  (HomotopyCompletion.homologyIso M n).inv ≫ edge M n

/-- The native homotopy-limit Milnor short complex keeps the same two inverse-system endpoints. -/
def holimSequence (n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (holimInjection M n) (holimEdge M n) (by
    simp only [holimInjection, holimEdge, Category.assoc,
      Iso.hom_inv_id_assoc, injection_edge])

/-- The holim sequence is transported through the actual completion map. -/
def holimSequenceIso (n : ℤ) : sequence M n ≅ holimSequence M n :=
  ShortComplex.isoMk (Iso.refl _) (HomotopyCompletion.homologyIso M n) (Iso.refl _)
    (by simp [sequence, holimSequence, holimInjection])
    (by simp [sequence, holimSequence, holimEdge])

/-- The actual truncation-holim Milnor sequence is short exact. -/
theorem holimSequence_shortExact (n : ℤ) : (holimSequence M n).ShortExact :=
  ShortComplex.shortExact_of_iso (holimSequenceIso M n).symm (sequence_shortExact M n)

/-- The holim edge retains the original finite projection after the earned inverse comparison. -/
@[reassoc]
theorem holimEdge_projection (n : ℤ) (k : ℕ) :
    holimEdge M n ≫ limit.π (currentTower M n) (op k) =
      (HomotopyCompletion.homologyIso M n).inv ≫
        homologyMap (FiniteColumns.projection M k) n := by
  simp only [holimEdge, Category.assoc, edge_projection]

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex)
  (hg : IsNegativeCyclicMap f p M N g)

/-- Actual normalized coefficient maps give the native map of Milnor sequences. -/
def sequenceMap (n : ℤ) : sequence M n ⟶ sequence N n :=
  (sequenceIso M n).hom ≫
    sequentialMilnorShortComplexMap
      (ColumnDifference.difference_epi M) (ColumnDifference.difference_epi N)
      (ColumnTower.map M N f g hg) (n - 1) n (by omega) ≫
      (sequenceIso N n).inv

/-- The preceding endpoint uses the actual induced concrete lim¹ map. -/
theorem sequenceMap_first (n : ℤ) :
    (sequenceMap M N f g hg n).τ₁ =
      sequentialLimOneMap (sequentialHomologyTowerMap (ColumnTower.map M N f g hg) (n - 1)) := by
  simp [sequenceMap, sequenceIso, sequentialMilnorShortComplexMap_τ₁]

/-- The middle component is the homology map of the original full negative-product map. -/
theorem sequenceMap_middle (n : ℤ) :
    (sequenceMap M N f g hg n).τ₂ = homologyMap g n := by
  simp only [sequenceMap, ShortComplex.comp_τ₂, sequenceIso,
    ShortComplex.isoMk_hom_τ₂, ShortComplex.isoMk_inv_τ₂,
    sequentialMilnorShortComplexMap_τ₂, productHomologyIso,
    homologyMapIso_hom, homologyMapIso_inv]
  rw [← homologyMap_comp, ← homologyMap_comp,
    ColumnLimit.productLimitIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The current endpoint is the actual limit map of the current homology tower. -/
theorem sequenceMap_last (n : ℤ) :
    (sequenceMap M N f g hg n).τ₃ =
      limMap (sequentialHomologyTowerMap (ColumnTower.map M N f g hg) n) := by
  simp [sequenceMap, sequenceIso, sequentialMilnorShortComplexMap_τ₃]

/-- The original full-product map commutes with the actual lim¹ injection. -/
@[reassoc]
theorem injection_naturality (n : ℤ) :
    injection M n ≫ homologyMap g n =
      sequentialLimOneMap
        (sequentialHomologyTowerMap (ColumnTower.map M N f g hg) (n - 1)) ≫ injection N n := by
  have h := (sequenceMap M N f g hg n).comm₁₂
  simpa only [sequence, sequenceMap_first, sequenceMap_middle] using h.symm

/-- The edge is natural in the actual finite-column maps and the original full-product map. -/
@[reassoc]
theorem edge_naturality (n : ℤ) :
    edge M n ≫ limMap (sequentialHomologyTowerMap (ColumnTower.map M N f g hg) n) =
      homologyMap g n ≫ edge N n := by
  have h := (sequenceMap M N f g hg n).comm₂₃
  simpa only [sequence, sequenceMap_middle, sequenceMap_last] using h.symm

/-- Native holim maps also preserve the same actual Milnor sequence. -/
def holimSequenceMap (n : ℤ) : holimSequence M n ⟶ holimSequence N n :=
  (holimSequenceIso M n).inv ≫ sequenceMap M N f g hg n ≫ (holimSequenceIso N n).hom

/-- The holim middle component is the homology map of the original native shifted-cone map. -/
theorem holimSequenceMap_middle (n : ℤ) :
    (holimSequenceMap M N f g hg n).τ₂ =
      homologyMap (HomotopyCompletion.map M N f g hg) n := by
  simp only [holimSequenceMap, ShortComplex.comp_τ₂, holimSequenceIso,
    ShortComplex.isoMk_hom_τ₂, ShortComplex.isoMk_inv_τ₂, sequenceMap_middle]
  rw [Category.assoc, HomotopyCompletion.homologyIso_hom_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionMilnor
