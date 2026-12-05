/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DeltaNaturality

/-!
# Naturality of the connecting map of continuous cohomology

The same-group naturality is the restriction form along the identity homomorphism, for locally
compact groups; it applies to the endomorphisms of a `TopRep.ContShortExact` short complex (the
identity followed by the zero map to the zero representation, over the trivial representation on
`k`) for compact groups; it also applies to the endomorphisms of the split `k ⟶ k × k ⟶ k` (first
inclusion, second projection), whose end terms are both nonzero for nontrivial `k`, for compact
groups; the restriction form applies along a continuous homomorphism of compact groups; and the
Tate–Shafarevich statement applies to any family of field extensions whose absolute Galois groups,
like that of the base field, are locally compact.
-/

namespace MathlibExtTest.DeltaNaturality

open CategoryTheory Topology TopRep ContinuousCohomology

variable {k G : Type} [Ring k] [TopologicalSpace k] [IsTopologicalRing k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trivial representation of `G` on `k`. -/
abbrev trivialRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G k)

/-- The zero representation. -/
abbrev zeroRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G PUnit)

/-- The short complex `k ⟶ k ⟶ 0` given by the identity and the zero map. -/
abbrev idZero : ShortComplex (TopRep k G) :=
  ShortComplex.mk (𝟙 (trivialRep : TopRep k G)) (0 : trivialRep ⟶ (zeroRep : TopRep k G))
    (by simp)

omit [IsTopologicalGroup G] in
theorem idZero_contShortExact : ContShortExact (idZero : ShortComplex (TopRep k G)) where
  isEmbedding_f := IsEmbedding.id
  exact y _ := ⟨y, rfl⟩
  exists_section := ⟨ContinuousMap.const _ 0, fun _ ↦ rfl⟩
  continuous_smul := continuous_snd

/-- The trivial representation of `G` on `k × k`. -/
abbrev trivialRep₂ : TopRep k G := TopRep.of (ContRepresentation.trivial k G (k × k))

/-- The first inclusion `k ⟶ k × k`. -/
abbrev inlHom : (trivialRep : TopRep k G) ⟶ trivialRep₂ :=
  TopRep.ofHom ⟨ContinuousLinearMap.inl k k k, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- The second projection `k × k ⟶ k`. -/
abbrev sndHom : (trivialRep₂ : TopRep k G) ⟶ trivialRep :=
  TopRep.ofHom ⟨ContinuousLinearMap.snd k k k, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- The split short complex `k ⟶ k × k ⟶ k`, with both end terms nonzero for nontrivial `k`. -/
abbrev splitSES : ShortComplex (TopRep k G) :=
  ShortComplex.mk inlHom sndHom (TopRep.hom_ext (ContIntertwiningMap.ext
    (ContinuousLinearMap.ext fun _ ↦ rfl)))

omit [IsTopologicalGroup G] in
theorem splitSES_contShortExact : ContShortExact (splitSES : ShortComplex (TopRep k G)) where
  isEmbedding_f := isEmbedding_prodMkLeft (0 : k)
  exact y hy := ⟨y.1, Prod.ext rfl hy.symm⟩
  exists_section := ⟨⟨fun z ↦ (0, z), by fun_prop⟩, fun _ ↦ rfl⟩
  continuous_smul := continuous_snd

-- Naturality for an endomorphism of the split `k ⟶ k × k ⟶ k`, for compact `G`.
example [CompactSpace G] (F : (splitSES : ShortComplex (TopRep k G)) ⟶ splitSES) (i : ℕ) :
    δ splitSES_contShortExact i (i + 1) rfl ≫
        (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₁ (i + 1)) =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₃ i) ≫
        δ splitSES_contShortExact i (i + 1) rfl :=
  δ_naturality _ _ F i (i + 1) rfl

-- The same-group naturality is the restriction form along the identity homomorphism, for locally
-- compact `G`.
example [LocallyCompactSpace G] {S₁ S₂ : ShortComplex (TopRep k G)} (h₁ : ContShortExact S₁)
    (h₂ : ContShortExact S₂) (F : S₁ ⟶ S₂) (i j : ℕ) (hij : i + 1 = j) :
    δ h₁ i j hij ≫ (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₁ j) =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₃ i) ≫ δ h₂ i j hij :=
  δ_naturality_res (.id G) h₁ h₂ F.τ₁ F.τ₂ F.τ₃ F.comm₁₂ F.comm₂₃ i j hij

-- Naturality for an endomorphism of `idZero`, for compact `G`.
example [CompactSpace G] (F : (idZero : ShortComplex (TopRep k G)) ⟶ idZero) (i : ℕ) :
    δ idZero_contShortExact i (i + 1) rfl ≫
        (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₁ (i + 1)) =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₃ i) ≫
        δ idZero_contShortExact i (i + 1) rfl :=
  δ_naturality _ _ F i (i + 1) rfl

-- Naturality along a continuous homomorphism, for compact groups.
example {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace G]
    [CompactSpace H] (φ : H →ₜ* G) {S : ShortComplex (TopRep k G)}
    {S' : ShortComplex (TopRep k H)} (hS : ContShortExact S) (hS' : ContShortExact S')
    (τ₁ : res φ S.X₁ ⟶ S'.X₁) (τ₂ : res φ S.X₂ ⟶ S'.X₂) (τ₃ : res φ S.X₃ ⟶ S'.X₃)
    (comm₁₂ : τ₁ ≫ S'.f = (resFunctor (φ : H →* G)).map S.f ≫ τ₂)
    (comm₂₃ : τ₂ ≫ S'.g = (resFunctor (φ : H →* G)).map S.g ≫ τ₃) (i : ℕ) :
    δ hS i (i + 1) rfl ≫ (forget₂ (TopModuleCat k) (ModuleCat k)).map (map φ τ₁ (i + 1)) =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map φ τ₃ i) ≫ δ hS' i (i + 1) rfl :=
  δ_naturality_res φ hS hS' τ₁ τ₂ τ₃ comm₁₂ comm₂₃ i (i + 1) rfl

-- The connecting map preserves Tate–Shafarevich groups, for any family of field extensions, when
-- the absolute Galois groups of the base field and of every extension are locally compact.
example {K V : Type} [Field K] (f : V → Type) [∀ w, Field (f w)] [∀ w, Algebra K (f w)]
    [LocallyCompactSpace (Field.absoluteGaloisGroup K)]
    [∀ w, LocallyCompactSpace (Field.absoluteGaloisGroup (f w))]
    {S : ShortComplex (TopRep ℤ (Field.absoluteGaloisGroup K))} (hS : ContShortExact S)
    {x : continuousCohomology 1 S.X₃} (hx : x ∈ tateShafarevich f S.X₃ 1) :
    (δ hS 1 2 rfl).hom x ∈ tateShafarevich f S.X₁ 2 :=
  δ_mem_tateShafarevich f hS 1 2 rfl hx

end MathlibExtTest.DeltaNaturality
