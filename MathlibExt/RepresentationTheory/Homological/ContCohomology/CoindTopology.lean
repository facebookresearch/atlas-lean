/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Topology of iterated coinduction

For a topological group `G`, Mathlib's continuous cohomology is built from the resolution
`X → C(G, X) → C(G, C(G, X)) → ⋯` (`TopRep.resolutionX`). This file records how the topological
properties needed for long exact sequences pass through that resolution:

* `TopRep.continuous_coind₁_smul`: for locally compact `G`, if `G` acts jointly continuously on
  `X`, it acts jointly continuously on `C(G, X)`.
* `TopRep.continuous_resolutionX_smul`: the same for every term of the resolution.
* `ContinuousCohomology.isEmbedding_resolutionMap`: an embedding `X ⟶ Y` induces embeddings of
  every term of the resolution.
* `ContinuousCohomology.exists_section_resolutionMap`: a continuous (not necessarily additive)
  section of `X ⟶ Y` induces continuous sections at every term of the resolution.
* `ContinuousCohomology.resolutionMap_eq_zero_iff`: exactness of `X₁ ⟶ X₂ ⟶ X₃` at `X₂`, with the
  first map an embedding, passes to every term of the resolution.
-/

@[expose] public section

universe u v

open CategoryTheory ContRepresentation Topology

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

namespace TopRep

/-- If `G` is a locally compact topological group and the action map `G × X → X` of a topological
representation `X` is jointly continuous, then the action map `G × C(G, X) → C(G, X)` of
`X.coind₁`, `(g, F) ↦ (x ↦ g • F (g⁻¹ * x))`, is jointly continuous. -/
theorem continuous_coind₁_smul [LocallyCompactSpace G] {X : TopRep k G}
    (h : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    Continuous fun p : G × X.coind₁ ↦ X.coind₁.ρ p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have : Continuous fun q : (G × C(G, X)) × G ↦ (q.1.1, q.1.2 (q.1.1⁻¹ * q.2)) :=
    continuous_fst.fst.prodMk (continuous_eval.comp
      (continuous_fst.snd.prodMk (continuous_fst.fst.inv.mul continuous_snd)))
  exact h.comp this

-- For locally compact `G`, joint continuity of the action passes to every term of the resolution.
theorem continuous_resolutionX_smul [LocallyCompactSpace G] {X : TopRep k G}
    (h : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    ∀ n, Continuous fun p : G × resolutionX X n ↦ (resolutionX X n).ρ p.1 p.2
  | 0 => h
  | n + 1 => continuous_coind₁_smul (continuous_resolutionX_smul h n)

end TopRep

namespace ContinuousCohomology

open TopRep

variable {X Y Z : TopRep k G}

-- An embedding induces embeddings at every term of the resolution.
theorem isEmbedding_resolutionMap (f : X ⟶ Y) (hf : IsEmbedding f) :
    ∀ n, IsEmbedding (resolutionMap (.id G) f n)
  | 0 => hf
  | n + 1 => ContinuousMap.isEmbedding_postcomp ⟨_, (resolutionMap (.id G) f n).hom.cont⟩
      (isEmbedding_resolutionMap f hf n)

-- A continuous, not necessarily additive, section of `g` induces continuous sections at every
-- term of the resolution.
theorem exists_section_resolutionMap (g : Y ⟶ Z) (s : C(Z, Y)) (hs : ∀ z, g (s z) = z) :
    ∀ n, ∃ s' : C(resolutionX Z n, resolutionX Y n),
      ∀ z, resolutionMap (.id G) g n (s' z) = z
  | 0 => ⟨s, hs⟩
  | n + 1 => by
    obtain ⟨s', hs'⟩ := exists_section_resolutionMap g s hs n
    exact ⟨⟨fun F ↦ s'.comp F, ContinuousMap.continuous_postcomp s'⟩,
      fun F ↦ ContinuousMap.ext fun x ↦ hs' (F x)⟩

-- Exactness at the middle term, with the first map an embedding, passes to every term of the
-- resolution.
theorem resolutionMap_eq_zero_iff (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsEmbedding f)
    (hfg : ∀ y, g y = 0 ↔ y ∈ Set.range f) :
    ∀ n (y : resolutionX Y n),
      resolutionMap (.id G) g n y = 0 ↔ y ∈ Set.range (resolutionMap (.id G) f n)
  | 0 => hfg
  | n + 1 => fun F ↦ by
    have ih := resolutionMap_eq_zero_iff f g hf hfg n
    constructor
    · intro hF
      have hx : ∀ x, ∃ a, resolutionMap (.id G) f n a = F x := fun x ↦
        (ih (F x)).1 (DFunLike.congr_fun hF x)
      choose a ha using hx
      have ha' : Continuous a :=
        (isEmbedding_resolutionMap f hf n).isInducing.continuous_iff.2
          (by simpa [Function.comp_def, ha] using F.continuous)
      exact ⟨⟨a, ha'⟩, ContinuousMap.ext fun x ↦ ha x⟩
    · rintro ⟨a, rfl⟩
      exact ContinuousMap.ext fun x ↦ (ih _).2 ⟨a x, rfl⟩

end ContinuousCohomology
