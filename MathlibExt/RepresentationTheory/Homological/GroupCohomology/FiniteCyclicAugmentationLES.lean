/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicConnectingPeriodicity

/-!
# The genuine cyclic augmentation coefficient sequence

The original group-ring augmentation is surjective by its free singleton
coordinates. Its native kernel sequence is therefore short exact. Regular
coefficient vanishing earns the positive connecting isomorphisms, and actual
scalar maps give diagrams through the kernel universal property.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable (k : Type u) {G : Type u} [CommRing k] [CommGroup G] [Fintype G]

abbrev regularCoefficientAugmentation : Rep.leftRegular k G ⟶ Rep.trivial k G k :=
  Rep.leftRegularHom (Rep.trivial k G k) 1

lemma regularCoefficientAugmentation_single (h : G) (a : k) :
    (regularCoefficientAugmentation k (G := G)).hom (.single h a) = a := by
  simpa only [regularCoefficientAugmentation, Representation.isTrivial_apply, smul_eq_mul,
    mul_one] using Rep.leftRegularHom_hom_single (A := Rep.trivial k G k) h (1 : k) a

instance regularCoefficientAugmentation_epi : Epi (regularCoefficientAugmentation k (G := G)) :=
  (Rep.epi_iff_surjective _).mpr
    (fun a => ⟨.single 1 a, regularCoefficientAugmentation_single k 1 a⟩)

abbrev augmentationCoefficientSequence : ShortComplex (Rep k G) :=
  ShortComplex.kernelSequence (regularCoefficientAugmentation k (G := G))

def augmentationCoefficientShortExact : (augmentationCoefficientSequence k (G := G)).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := inferInstance
  epi_g := inferInstance

/-- Positive dimension shifting follows from the actual regular middle coefficient. -/
def augmentationConnectingIso (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
    (i : ℕ) [NeZero i] :
    groupCohomology (Rep.trivial k G k) i ≅
      groupCohomology (kernel (regularCoefficientAugmentation k (G := G))) (i + 1) := by
  letI := nativeConnecting_regularMiddle_isIso g hg (augmentationCoefficientShortExact k) rfl i
  exact asIso (groupCohomology.δ (augmentationCoefficientShortExact k) i (i + 1) rfl)

/-- The actual scalar diagram of the genuine kernel/augmentation coefficient sequence. -/
def augmentationScalarDiagram (s : k) :
    augmentationCoefficientSequence k (G := G) ⟶ augmentationCoefficientSequence k (G := G) := by
  let p : Rep.leftRegular k G ⟶ Rep.leftRegular k G := s • 𝟙 _
  let q : Rep.trivial k G k ⟶ Rep.trivial k G k := s • 𝟙 _
  have w : regularCoefficientAugmentation k ≫ q = p ≫ regularCoefficientAugmentation k := by
    simp only [p, q, comp_smul, smul_comp, Category.comp_id, Category.id_comp]
  exact {
    τ₁ := kernel.map (regularCoefficientAugmentation k) (regularCoefficientAugmentation k) p q w
    τ₂ := p
    τ₃ := q
    comm₁₂ := by simp only [ShortComplex.kernelSequence, kernel.map, kernel.lift_ι]
    comm₂₃ := w }

@[reassoc]
lemma augmentationConnecting_scalar_naturality (s : k) (i : ℕ) :
    groupCohomology.δ (augmentationCoefficientShortExact k (G := G)) i (i + 1) rfl ≫
      groupCohomology.map (MonoidHom.id G) (augmentationScalarDiagram k s).τ₁ (i + 1) =
      groupCohomology.map (MonoidHom.id G) (augmentationScalarDiagram k s).τ₃ i ≫
        groupCohomology.δ (augmentationCoefficientShortExact k) i (i + 1) rfl :=
  groupCohomology.δ_naturality (augmentationCoefficientShortExact k)
    (augmentationCoefficientShortExact k) (augmentationScalarDiagram k s) i (i + 1) rfl

end Rep.FiniteCyclicGroup
