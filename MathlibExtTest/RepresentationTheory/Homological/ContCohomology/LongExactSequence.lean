/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence

/-!
# The long exact sequence of continuous cohomology

The connecting map exists for the satisfiable `k ⟶ k ⟶ 0` over a compact group, unfolds to the
conjugate of the snake-lemma connecting map, and the three short complexes are the expected ones;
the exactness and `IsZero` statements apply as stated. The split `k ⟶ k × k ⟶ k` (first
inclusion, second projection), whose end terms are both nonzero for nontrivial `k`, satisfies
`TopRep.ContShortExact`, and its long exact sequence holds over a compact group. The degree-zero
connecting map `δ₀` and the short complexes through it unfold as expected, and
`longExactSequence_exact` applies, to the split sequence too.
-/

namespace MathlibExtTest.ContLongExactSequence

open CategoryTheory Limits Topology TopRep ContinuousCohomology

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

-- The connecting map of `k ⟶ k ⟶ 0` in degrees `0 → 1`, for a compact group.
noncomputable example [CompactSpace G] :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology 0 (zeroRep : TopRep k G)) ⟶
      (forget₂ (TopModuleCat k) (ModuleCat k)).obj
        (continuousCohomology 1 (trivialRep : TopRep k G)) :=
  δ idZero_contShortExact 0 1 rfl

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

-- The long exact sequence of `k ⟶ k × k ⟶ k` at the three positions, for a compact group.
example [CompactSpace G] (i : ℕ) :
    (mapShortComplex₂ (splitSES : ShortComplex (TopRep k G)) i).Exact ∧
      (mapShortComplex₁ (splitSES_contShortExact (k := k) (G := G)) (rfl : i + 1 = i + 1)).Exact ∧
      (mapShortComplex₃ (splitSES_contShortExact (k := k) (G := G)) (rfl : i + 1 = i + 1)).Exact :=
  ⟨mapShortComplex₂_exact splitSES_contShortExact i, mapShortComplex₁_exact _ rfl,
    mapShortComplex₃_exact _ rfl⟩

section General

variable [LocallyCompactSpace G] {S : ShortComplex (TopRep k G)} (hS : ContShortExact S)

-- `δ` is the snake-lemma connecting map conjugated by `toModuleCatHomologyIso`.
example (i j : ℕ) (hij : i + 1 = j) :
    δ hS i j hij = (toModuleCatHomologyIso S.X₃ i).hom ≫
      (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫
        (toModuleCatHomologyIso S.X₁ j).inv := rfl

-- The three short complexes have the expected maps.
example (i j : ℕ) (hij : i + 1 = j) : (mapShortComplex₁ hS hij).f = δ hS i j hij := rfl

example (i j : ℕ) (hij : i + 1 = j) :
    (mapShortComplex₁ hS hij).g =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.f j) := rfl

example (i : ℕ) :
    (mapShortComplex₂ S i).f = (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.f i) :=
  rfl

example (i j : ℕ) (hij : i + 1 = j) :
    (mapShortComplex₃ hS hij).f =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.g i) := rfl

example (i : ℕ) :
    (mapShortComplex₂ S i).g = (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.g i) :=
  rfl

example (i j : ℕ) (hij : i + 1 = j) : (mapShortComplex₃ hS hij).g = δ hS i j hij := rfl

-- The long exact sequence at the three positions.
example (i : ℕ) : (mapShortComplex₂ S i).Exact ∧ (mapShortComplex₁ hS (rfl : i + 1 = i + 1)).Exact ∧
    (mapShortComplex₃ hS (rfl : i + 1 = i + 1)).Exact :=
  ⟨mapShortComplex₂_exact hS i, mapShortComplex₁_exact hS rfl, mapShortComplex₃_exact hS rfl⟩

-- Vanishing of the middle term makes `δ` an isomorphism.
example (n : ℕ)
    (h : IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n S.X₂)))
    (hs : IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj
      (continuousCohomology (n + 1) S.X₂))) :
    Epi (δ hS n (n + 1) rfl) ∧ Mono (δ hS n (n + 1) rfl) ∧ IsIso (δ hS n (n + 1) rfl) :=
  ⟨epi_δ_of_isZero hS n hs, mono_δ_of_isZero hS n h, isIso_δ_of_isZero hS n h hs⟩

-- `δ₀` is `δ` in degree `0` after the inverse of `zeroIso`.
example : δ₀ hS = (forget₂ (TopModuleCat k) (ModuleCat k)).map (zeroIso S.X₃).inv ≫
    δ hS 0 1 rfl := rfl

-- The two degree-zero short complexes have the expected maps.
example : (invariantsShortComplex₃ hS).f =
    (forget₂ (TopModuleCat k) (ModuleCat k)).map ((invariantsFunctor k G).map S.g) := rfl

example : (invariantsShortComplex₃ hS).g = δ₀ hS := rfl

example : (invariantsShortComplex₁ hS).f = δ₀ hS := rfl

example : (invariantsShortComplex₁ hS).g =
    (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.f 1) := rfl

-- The sequence from the invariants on: injective at `X₁^G`, exact at `X₂^G`, `X₃^G`, `H¹(G, X₁)`.
example : Function.Injective ((forget₂ (TopModuleCat k) (ModuleCat k)).map
      ((invariantsFunctor k G).map S.f)).hom ∧
    (S.map (invariantsFunctor k G ⋙ forget₂ (TopModuleCat k) (ModuleCat k))).Exact ∧
    (invariantsShortComplex₃ hS).Exact ∧ (invariantsShortComplex₁ hS).Exact :=
  ⟨(longExactSequence_exact hS).1, (longExactSequence_exact hS).2.1,
    (longExactSequence_exact hS).2.2.1, (longExactSequence_exact hS).2.2.2.1⟩

end General

-- The whole long exact sequence of `k ⟶ k × k ⟶ k`, for a compact group.
example [CompactSpace G] := longExactSequence_exact (splitSES_contShortExact (k := k) (G := G))

end MathlibExtTest.ContLongExactSequence
