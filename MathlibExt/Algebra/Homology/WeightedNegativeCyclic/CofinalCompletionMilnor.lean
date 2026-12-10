/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalIndexNaturality
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageCompletion
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionMilnor
public import Mathlib.Algebra.Category.ModuleCat.AB
public meta import Lean.Elab.Tactic.Omega

/-!
# Milnor sequences of cofinal negative-cyclic completion

The strict cofinal column-limit isomorphism transports the column Milnor
sequence to the cohomology of the full negative-cyclic product. It retains
lim¹ of the preceding cofinal homology tower and the limit of the current
one. Every edge component is the corresponding finite-column quotient.

Index transformations induce maps of these sequences with identity on
full-product cohomology. For arbitrary additive coefficient functors,
preservation of the actual column-tower limit gives the analogous sequence
with middle term H(Φ(M)); exactness of Φ is not used.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalCompletionMilnor

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p) (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) [ι.Initial]

abbrev precedingTower (q : ℤ) :=
  sequentialHomologyTower (CofinalColumnLimit.tower M ι) (q - 1)
abbrev currentTower (q : ℤ) :=
  sequentialHomologyTower (CofinalColumnLimit.tower M ι) q

def productHomologyIso (q : ℤ) :
    M.complex.homology q ≅ (limit (CofinalColumnLimit.tower M ι)).homology q :=
  homologyMapIso (CofinalColumnLimit.strictIso M ι) q

def injection (q : ℤ) :
    sequentialLimOne (precedingTower M ι q) ⟶ M.complex.homology q :=
  sequentialMilnorInjection (CofinalColumnLimit.tower M ι)
    (CofinalColumnDifference.difference_epi M ι) (q - 1) q (by omega) ≫
      (productHomologyIso M ι q).inv

def edge (q : ℤ) :
    M.complex.homology q ⟶ limit (currentTower M ι q) :=
  (productHomologyIso M ι q).hom ≫
    sequentialMilnorEdge (CofinalColumnLimit.tower M ι)
      (CofinalColumnDifference.difference_epi M ι) (q - 1) q (by omega)

private theorem injection_edge (q : ℤ) : injection M ι q ≫ edge M ι q = 0 := by
  simp only [injection, edge, Category.assoc, Iso.inv_hom_id_assoc]
  exact sequentialMilnorInjection_comp_edge (CofinalColumnLimit.tower M ι)
    (CofinalColumnDifference.difference_epi M ι) (q - 1) q (by omega)

def sequence (q : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (injection M ι q) (edge M ι q) (injection_edge M ι q)

def sequenceIso (q : ℤ) :
    sequence M ι q ≅ sequentialMilnorShortComplex (CofinalColumnLimit.tower M ι)
      (CofinalColumnDifference.difference_epi M ι) (q - 1) q (by omega) :=
  ShortComplex.isoMk (Iso.refl _) (productHomologyIso M ι q) (Iso.refl _)
    (by simp [sequence, injection])
    (by simp [sequence, edge])

theorem sequence_shortExact (q : ℤ) : (sequence M ι q).ShortExact :=
  ShortComplex.shortExact_of_iso (sequenceIso M ι q)
    (sequentialMilnorShortComplex_shortExact (CofinalColumnLimit.tower M ι)
      (CofinalColumnDifference.difference_epi M ι) (q - 1) q (by omega))

@[reassoc]
theorem edge_projection (q : ℤ) (k : ℕ) :
    edge M ι q ≫ limit.π (currentTower M ι q) (op k) =
      homologyMap (FiniteColumns.projection M
        (CofinalColumnLimit.width ι (op k))) q := by
  simp only [edge, Category.assoc]
  rw [sequentialMilnorEdge_π, productHomologyIso, homologyMapIso_hom,
    ← homologyMap_comp, CofinalColumnLimit.strictIso_hom_π]

def holimSequence (q : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    (injection M ι q ≫ (CofinalHomotopyCompletion.homologyIso M ι q).hom)
    ((CofinalHomotopyCompletion.homologyIso M ι q).inv ≫ edge M ι q) (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, injection_edge])

def holimSequenceIso (q : ℤ) : sequence M ι q ≅ holimSequence M ι q :=
  ShortComplex.isoMk (Iso.refl _) (CofinalHomotopyCompletion.homologyIso M ι q) (Iso.refl _)
    (by simp [sequence, holimSequence])
    (by simp [sequence, holimSequence])

theorem holimSequence_shortExact (q : ℤ) : (holimSequence M ι q).ShortExact :=
  ShortComplex.shortExact_of_iso (holimSequenceIso M ι q).symm (sequence_shortExact M ι q)

variable {κ : ℕᵒᵖ ⥤ ℕᵒᵖ} [κ.Initial] (a : ι ⟶ κ)

def indexMap (q : ℤ) : sequence M ι q ⟶ sequence M κ q :=
  (sequenceIso M ι q).hom ≫
    sequentialMilnorShortComplexMap
      (CofinalColumnDifference.difference_epi M ι)
      (CofinalColumnDifference.difference_epi M κ)
      (Functor.whiskerRight a (ColumnTower.tower M)) (q - 1) q (by omega) ≫
    (sequenceIso M κ q).inv

theorem indexMap_first (q : ℤ) : (indexMap M ι a q).τ₁ =
    sequentialLimOneMap (sequentialHomologyTowerMap
      (Functor.whiskerRight a (ColumnTower.tower M)) (q - 1)) := by
  simp [indexMap, sequenceIso, sequentialMilnorShortComplexMap_τ₁]

theorem indexMap_middle (q : ℤ) : (indexMap M ι a q).τ₂ = 𝟙 (M.complex.homology q) := by
  simp only [indexMap, ShortComplex.comp_τ₂, sequenceIso,
    ShortComplex.isoMk_hom_τ₂, ShortComplex.isoMk_inv_τ₂,
    sequentialMilnorShortComplexMap_τ₂, productHomologyIso,
    homologyMapIso_hom, homologyMapIso_inv]
  have h : (CofinalColumnLimit.strictIso M ι).hom ≫
      limMap (Functor.whiskerRight a (ColumnTower.tower M)) ≫
      (CofinalColumnLimit.strictIso M κ).inv = 𝟙 M.complex := by
    rw [← Category.assoc, CofinalIndexNaturality.strict_naturality, Iso.hom_inv_id]
  simpa only [homologyMap_comp, homologyMap_id] using
    congrArg (fun g => homologyMap g q) h

theorem indexMap_last (q : ℤ) : (indexMap M ι a q).τ₃ =
    limMap (sequentialHomologyTowerMap
      (Functor.whiskerRight a (ColumnTower.tower M)) q) := by
  simp [indexMap, sequenceIso, sequentialMilnorShortComplexMap_τ₃]

/-- The lim¹ and limit endpoint maps are compatible with the same negative-product class. -/
@[reassoc]
theorem injection_index (q : ℤ) :
    sequentialLimOneMap (sequentialHomologyTowerMap
        (Functor.whiskerRight a (ColumnTower.tower M)) (q - 1)) ≫ injection M κ q =
      injection M ι q := by
  have h := (indexMap M ι a q).comm₁₂
  simpa only [sequence, indexMap_first, indexMap_middle, Category.comp_id] using h

@[reassoc]
theorem edge_index (q : ℤ) :
    edge M ι q ≫ limMap (sequentialHomologyTowerMap
        (Functor.whiskerRight a (ColumnTower.tower M)) q) = edge M κ q := by
  have h := (indexMap M ι a q).comm₂₃
  simpa only [sequence, indexMap_last, indexMap_middle, Category.id_comp] using h.symm

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex)
  (hg : IsNegativeCyclicMap f p M N g)

def modelMap (q : ℤ) : sequence M ι q ⟶ sequence N ι q :=
  (sequenceIso M ι q).hom ≫
    sequentialMilnorShortComplexMap
      (CofinalColumnDifference.difference_epi M ι)
      (CofinalColumnDifference.difference_epi N ι)
      (Functor.whiskerLeft ι (ColumnTower.map M N f g hg)) (q - 1) q (by omega) ≫
    (sequenceIso N ι q).inv

theorem modelMap_first (q : ℤ) : (modelMap M ι N f g hg q).τ₁ =
    sequentialLimOneMap (sequentialHomologyTowerMap
      (Functor.whiskerLeft ι (ColumnTower.map M N f g hg)) (q - 1)) := by
  simp [modelMap, sequenceIso, sequentialMilnorShortComplexMap_τ₁]

theorem modelMap_middle (q : ℤ) :
    (modelMap M ι N f g hg q).τ₂ = homologyMap g q := by
  simp only [modelMap, ShortComplex.comp_τ₂, sequenceIso,
    ShortComplex.isoMk_hom_τ₂, ShortComplex.isoMk_inv_τ₂,
    sequentialMilnorShortComplexMap_τ₂, productHomologyIso,
    homologyMapIso_hom, homologyMapIso_inv]
  have h : (CofinalColumnLimit.strictIso M ι).hom ≫
      limMap (Functor.whiskerLeft ι (ColumnTower.map M N f g hg)) ≫
      (CofinalColumnLimit.strictIso N ι).inv = g := by
    rw [← Category.assoc, CofinalHomotopyCompletion.strict_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [homologyMap_comp] using congrArg (fun b => homologyMap b q) h

theorem modelMap_last (q : ℤ) : (modelMap M ι N f g hg q).τ₃ =
    limMap (sequentialHomologyTowerMap
      (Functor.whiskerLeft ι (ColumnTower.map M N f g hg)) q) := by
  simp [modelMap, sequenceIso, sequentialMilnorShortComplexMap_τ₃]

/-- The preceding lim¹ map commutes with the actual mixed-model map on product cohomology. -/
@[reassoc]
theorem injection_model (q : ℤ) :
    sequentialLimOneMap (sequentialHomologyTowerMap
        (Functor.whiskerLeft ι (ColumnTower.map M N f g hg)) (q - 1)) ≫ injection N ι q =
      injection M ι q ≫ homologyMap g q := by
  have h := (modelMap M ι N f g hg q).comm₁₂
  simpa only [sequence, modelMap_first, modelMap_middle] using h

/-- Current cohomology quotients commute with the same normalized model map. -/
@[reassoc]
theorem edge_model (q : ℤ) :
    homologyMap g q ≫ edge N ι q = edge M ι q ≫
      limMap (sequentialHomologyTowerMap
        (Functor.whiskerLeft ι (ColumnTower.map M N f g hg)) q) := by
  have h := (modelMap M ι N f g hg q).comm₂₃
  simpa only [sequence, modelMap_last, modelMap_middle] using h

section AdditiveImages

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  (Φ : ModuleCat.{u} R ⥤ D) [Φ.Additive]

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "A" => CofinalFunctorImageCompletion.tower Φ M ι

variable [PreservesLimit (ColumnTower.tower M) F]

def imageProductHomologyIso (q : ℤ) :
    (F.obj M.complex).homology q ≅ (limit A).homology q :=
  homologyMapIso (asIso (CofinalFunctorImageCompletion.strictMap Φ M ι)) q

def imageInjection (q : ℤ) :
    sequentialLimOne (sequentialHomologyTower A (q - 1)) ⟶ (F.obj M.complex).homology q :=
  sequentialMilnorInjection A (CofinalFunctorImageCompletion.difference_epi Φ M ι)
    (q - 1) q (by omega) ≫ (imageProductHomologyIso M ι Φ q).inv

def imageEdge (q : ℤ) :
    (F.obj M.complex).homology q ⟶ limit (sequentialHomologyTower A q) :=
  (imageProductHomologyIso M ι Φ q).hom ≫
    sequentialMilnorEdge A (CofinalFunctorImageCompletion.difference_epi Φ M ι)
      (q - 1) q (by omega)

def imageSequence (q : ℤ) : ShortComplex D :=
  ShortComplex.mk (imageInjection M ι Φ q) (imageEdge M ι Φ q) (by
    simp only [imageInjection, imageEdge, Category.assoc, Iso.inv_hom_id_assoc]
    exact sequentialMilnorInjection_comp_edge A
      (CofinalFunctorImageCompletion.difference_epi Φ M ι) (q - 1) q (by omega))

def imageSequenceIso (q : ℤ) :
    imageSequence M ι Φ q ≅ sequentialMilnorShortComplex A
      (CofinalFunctorImageCompletion.difference_epi Φ M ι) (q - 1) q (by omega) :=
  ShortComplex.isoMk (Iso.refl _) (imageProductHomologyIso M ι Φ q) (Iso.refl _)
    (by simp [imageSequence, imageInjection])
    (by simp [imageSequence, imageEdge])

/-- The actual coefficient-image cohomology has a Milnor row without exactness of Φ. -/
theorem imageSequence_shortExact (q : ℤ) : (imageSequence M ι Φ q).ShortExact :=
  ShortComplex.shortExact_of_iso (imageSequenceIso M ι Φ q)
    (sequentialMilnorShortComplex_shortExact A
      (CofinalFunctorImageCompletion.difference_epi Φ M ι) (q - 1) q (by omega))

@[reassoc]
theorem imageEdge_projection (q : ℤ) (k : ℕ) :
    imageEdge M ι Φ q ≫ limit.π (sequentialHomologyTower A q) (op k) =
      homologyMap (F.map (FiniteColumns.projection M
        (CofinalColumnLimit.width ι (op k)))) q := by
  simp only [imageEdge, Category.assoc]
  rw [sequentialMilnorEdge_π, imageProductHomologyIso, homologyMapIso_hom,
    asIso_hom, ← homologyMap_comp, CofinalFunctorImageCompletion.strictMap_projection]

variable [PreservesLimit (ColumnTower.tower N) F]

def imageModelMap (q : ℤ) : imageSequence M ι Φ q ⟶ imageSequence N ι Φ q :=
  (imageSequenceIso M ι Φ q).hom ≫
    sequentialMilnorShortComplexMap
      (CofinalFunctorImageCompletion.difference_epi Φ M ι)
      (CofinalFunctorImageCompletion.difference_epi Φ N ι)
      (Functor.whiskerLeft ι (Functor.whiskerRight (ColumnTower.map M N f g hg) F))
        (q - 1) q (by omega) ≫
    (imageSequenceIso N ι Φ q).inv

theorem imageModelMap_first (q : ℤ) : (imageModelMap M ι N f g hg Φ q).τ₁ =
    sequentialLimOneMap (sequentialHomologyTowerMap
      (Functor.whiskerLeft ι (Functor.whiskerRight (ColumnTower.map M N f g hg) F))
        (q - 1)) := by
  simp [imageModelMap, imageSequenceIso, sequentialMilnorShortComplexMap_τ₁]

theorem imageModelMap_middle (q : ℤ) :
    (imageModelMap M ι N f g hg Φ q).τ₂ = homologyMap (F.map g) q := by
  simp only [imageModelMap, ShortComplex.comp_τ₂, imageSequenceIso,
    ShortComplex.isoMk_hom_τ₂, ShortComplex.isoMk_inv_τ₂,
    sequentialMilnorShortComplexMap_τ₂, imageProductHomologyIso,
    homologyMapIso_hom, homologyMapIso_inv, asIso_hom]
  have h : CofinalFunctorImageCompletion.strictMap Φ M ι ≫
      limMap (Functor.whiskerLeft ι
        (Functor.whiskerRight (ColumnTower.map M N f g hg) F)) ≫
      (asIso (CofinalFunctorImageCompletion.strictMap Φ N ι)).inv = F.map g := by
    rw [← Category.assoc, CofinalFunctorImageCompletion.strictMap_model, Category.assoc]
    change F.map g ≫ (asIso (CofinalFunctorImageCompletion.strictMap Φ N ι)).hom ≫
      (asIso (CofinalFunctorImageCompletion.strictMap Φ N ι)).inv = F.map g
    rw [Iso.hom_inv_id, Category.comp_id]
  simpa only [homologyMap_comp] using congrArg (fun b => homologyMap b q) h

theorem imageModelMap_last (q : ℤ) : (imageModelMap M ι N f g hg Φ q).τ₃ =
    limMap (sequentialHomologyTowerMap
      (Functor.whiskerLeft ι (Functor.whiskerRight (ColumnTower.map M N f g hg) F)) q) := by
  simp [imageModelMap, imageSequenceIso, sequentialMilnorShortComplexMap_τ₃]

/-- The coefficient-image lim¹ map uses actual cohomology of the mapped model. -/
@[reassoc]
theorem imageInjection_model (q : ℤ) :
    sequentialLimOneMap (sequentialHomologyTowerMap
        (Functor.whiskerLeft ι (Functor.whiskerRight (ColumnTower.map M N f g hg) F))
          (q - 1)) ≫ imageInjection N ι Φ q =
      imageInjection M ι Φ q ≫ homologyMap (F.map g) q := by
  have h := (imageModelMap M ι N f g hg Φ q).comm₁₂
  simpa only [imageSequence, imageModelMap_first, imageModelMap_middle] using h

/-- The coefficient-image edge is natural without an identification of H(Φ(M)) with Φ(H(M)). -/
@[reassoc]
theorem imageEdge_model (q : ℤ) :
    homologyMap (F.map g) q ≫ imageEdge N ι Φ q = imageEdge M ι Φ q ≫
      limMap (sequentialHomologyTowerMap
        (Functor.whiskerLeft ι (Functor.whiskerRight (ColumnTower.map M N f g hg) F)) q) := by
  have h := (imageModelMap M ι N f g hg Φ q).comm₂₃
  simpa only [imageSequence, imageModelMap_last, imageModelMap_middle] using h

end AdditiveImages

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalCompletionMilnor
