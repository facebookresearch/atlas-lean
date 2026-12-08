/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/RepresentationTheory/Homological/GroupCohomology/LongExactSequence.lean` (Mathlib):
Copyright (c) 2025 Amelia Livingston. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Amelia Livingston
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ShortExact
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# The long exact sequence of continuous cohomology

Let `0 → X₁ → X₂ → X₃ → 0` be a short complex of topological representations of a locally compact
group `G` satisfying `TopRep.ContShortExact` (the first map an embedding, exactness in the middle,
a continuous section of the second map, joint continuity on `X₂`). Its continuous cochains form a
short exact sequence of complexes of `k`-modules
(`ContinuousCohomology.map_cochainsModuleCatFunctor_shortExact`), so the snake lemma in
`ModuleCat k` gives the connecting map `ContinuousCohomology.δ` on the underlying modules of
continuous cohomology, and the long exact sequence
`⋯ → Hⁱ(X₁) → Hⁱ(X₂) → Hⁱ(X₃) → Hⁱ⁺¹(X₁) → ⋯`.

The main declarations:
* `ContinuousCohomology.toModuleCatHomologyIso`: the underlying module of `Hⁿ(G, A)` is the
  homology of the forgotten cochain complex;
* `ContinuousCohomology.δ`: the connecting map;
* `ContinuousCohomology.mapShortComplex₁/₂/₃` and their exactness `mapShortComplex₁_exact`, …;
* `ContinuousCohomology.epi_δ_of_isZero`, `mono_δ_of_isZero`, `isIso_δ_of_isZero`.

Except for `toModuleCatHomologyIso`, this interface mirrors Mathlib's long exact sequence of group
cohomology (`Mathlib/RepresentationTheory/Homological/GroupCohomology/LongExactSequence.lean`):
the names and statement shapes of `δ`, `mapShortComplex₁/₂/₃`, their exactness lemmas and
`epi_δ_of_isZero`, `mono_δ_of_isZero`, `isIso_δ_of_isZero`, and the wording of the comments on
`δ`, the short complexes and their exactness, follow that file. The definitions and proofs here
are different: they transport the snake-lemma sequence of the forgotten cochain complexes along
`toModuleCatHomologyIso`. The connecting map is a map of underlying modules; `TopModuleCat k` is
not abelian in general.
-/

@[expose] public section

universe u v

open CategoryTheory Limits TopRep

namespace ContinuousCohomology

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

-- The underlying module of `Hⁿ(G, A)` is the homology of the forgotten cochain complex.
noncomputable def toModuleCatHomologyIso (A : TopRep k G) (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n A) ≅
      ((cochainsModuleCatFunctor k G).obj A).homology n :=
  (((homogeneousCochains A).sc n).mapHomologyIso (forget₂ (TopModuleCat k) (ModuleCat k))).symm

-- Naturality of `toModuleCatHomologyIso`.
@[reassoc]
lemma toModuleCatHomologyIso_hom_naturality {A B : TopRep k G} (φ : A ⟶ B) (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) φ n) ≫
        (toModuleCatHomologyIso B n).hom =
      (toModuleCatHomologyIso A n).hom ≫
        HomologicalComplex.homologyMap ((cochainsModuleCatFunctor k G).map φ) n :=
  ShortComplex.mapHomologyIso_inv_naturality _ _

-- Naturality of `toModuleCatHomologyIso`, inverse form.
@[reassoc]
lemma toModuleCatHomologyIso_inv_naturality {A B : TopRep k G} (φ : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap ((cochainsModuleCatFunctor k G).map φ) n ≫
        (toModuleCatHomologyIso B n).inv =
      (toModuleCatHomologyIso A n).inv ≫
        (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) φ n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (cochainsMap (.id G) φ))
    (forget₂ (TopModuleCat k) (ModuleCat k))

variable [LocallyCompactSpace G] {S : ShortComplex (TopRep k G)} (hS : ContShortExact S)

/-- The connecting map `Hⁱ(G, X₃) → Hʲ(G, X₁)`, `j = i + 1`, of a short complex
`0 → X₁ → X₂ → X₃ → 0` of topological representations of a locally compact group `G` satisfying
`TopRep.ContShortExact`, as a map of the underlying `k`-modules: the connecting map of the short
exact sequence of continuous cochain complexes, read through the identification of the
underlying module of continuous cohomology with the homology of the forgotten cochain complex
(`toModuleCatHomologyIso`). -/
noncomputable def δ (i j : ℕ) (hij : i + 1 = j) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology i S.X₃) ⟶
      (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology j S.X₁) :=
  (toModuleCatHomologyIso S.X₃ i).hom ≫ (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫
    (toModuleCatHomologyIso S.X₁ j).inv

-- The short complex `Hⁱ(G, X₃) ⟶ Hʲ(G, X₁) ⟶ Hʲ(G, X₂)` of underlying modules.
noncomputable abbrev mapShortComplex₁ {i j : ℕ} (hij : i + 1 = j) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (δ hS i j hij)
    ((forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.f j)) (by
      have h := (map_cochainsModuleCatFunctor_shortExact hS).δ_comp i j hij
      simp only [ShortComplex.map_f] at h
      have h2 : (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫
          HomologicalComplex.homologyMap ((cochainsModuleCatFunctor k G).map S.f) j ≫
            (toModuleCatHomologyIso S.X₂ j).inv = 0 := by
        rw [← Category.assoc, h, zero_comp]
      rw [δ, Category.assoc, Category.assoc, ← toModuleCatHomologyIso_inv_naturality]
      exact (congrArg ((toModuleCatHomologyIso S.X₃ i).hom ≫ ·) h2).trans comp_zero)

variable (S) in
-- The short complex `Hⁱ(G, X₁) ⟶ Hⁱ(G, X₂) ⟶ Hⁱ(G, X₃)` of underlying modules.
noncomputable abbrev mapShortComplex₂ (i : ℕ) : ShortComplex (ModuleCat k) :=
  S.map (homogeneousCochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ i ⋙
    forget₂ (TopModuleCat k) (ModuleCat k))

-- The short complex `Hⁱ(G, X₂) ⟶ Hⁱ(G, X₃) ⟶ Hʲ(G, X₁)` of underlying modules.
noncomputable abbrev mapShortComplex₃ {i j : ℕ} (hij : i + 1 = j) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk ((forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.g i))
    (δ hS i j hij) (by
      have h := (map_cochainsModuleCatFunctor_shortExact hS).comp_δ i j hij
      simp only [ShortComplex.map_g] at h
      have h2 : HomologicalComplex.homologyMap ((cochainsModuleCatFunctor k G).map S.g) i ≫
          (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫
            (toModuleCatHomologyIso S.X₁ j).inv = 0 := by
        rw [← Category.assoc, h, zero_comp]
      rw [δ, ← Category.assoc, toModuleCatHomologyIso_hom_naturality, Category.assoc, h2,
        comp_zero])

-- Exactness of `Hⁱ(G, X₃) ⟶ Hʲ(G, X₁) ⟶ Hʲ(G, X₂)`.
lemma mapShortComplex₁_exact {i j : ℕ} (hij : i + 1 = j) : (mapShortComplex₁ hS hij).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).2
    ((map_cochainsModuleCatFunctor_shortExact hS).homology_exact₁ i j hij)
  exact ShortComplex.isoMk (toModuleCatHomologyIso S.X₃ i) (toModuleCatHomologyIso S.X₁ j)
    (toModuleCatHomologyIso S.X₂ j) (by simp [δ])
    (toModuleCatHomologyIso_hom_naturality S.f j).symm

include hS in
-- Exactness of `Hⁱ(G, X₁) ⟶ Hⁱ(G, X₂) ⟶ Hⁱ(G, X₃)`.
lemma mapShortComplex₂_exact (i : ℕ) : (mapShortComplex₂ S i).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).2
    ((map_cochainsModuleCatFunctor_shortExact hS).homology_exact₂ i)
  exact ShortComplex.isoMk (toModuleCatHomologyIso S.X₁ i) (toModuleCatHomologyIso S.X₂ i)
    (toModuleCatHomologyIso S.X₃ i) (toModuleCatHomologyIso_hom_naturality S.f i).symm
    (toModuleCatHomologyIso_hom_naturality S.g i).symm

-- Exactness of `Hⁱ(G, X₂) ⟶ Hⁱ(G, X₃) ⟶ Hʲ(G, X₁)`.
lemma mapShortComplex₃_exact {i j : ℕ} (hij : i + 1 = j) : (mapShortComplex₃ hS hij).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).2
    ((map_cochainsModuleCatFunctor_shortExact hS).homology_exact₃ i j hij)
  exact ShortComplex.isoMk (toModuleCatHomologyIso S.X₂ i) (toModuleCatHomologyIso S.X₃ i)
    (toModuleCatHomologyIso S.X₁ j) (toModuleCatHomologyIso_hom_naturality S.g i).symm
    (by simp [δ])

-- `δ` is surjective when `Hⁿ⁺¹(G, X₂) = 0`.
theorem epi_δ_of_isZero (n : ℕ)
    (h : IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj
      (continuousCohomology (n + 1) S.X₂))) :
    Epi (δ hS n (n + 1) rfl) := by
  have : Epi ((map_cochainsModuleCatFunctor_shortExact hS).δ n (n + 1) rfl) :=
    ShortComplex.SnakeInput.epi_δ _ (h.of_iso (toModuleCatHomologyIso S.X₂ (n + 1)).symm)
  unfold δ
  infer_instance

-- `δ` is injective when `Hⁿ(G, X₂) = 0`.
theorem mono_δ_of_isZero (n : ℕ)
    (h : IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n S.X₂))) :
    Mono (δ hS n (n + 1) rfl) := by
  have : Mono ((map_cochainsModuleCatFunctor_shortExact hS).δ n (n + 1) rfl) :=
    ShortComplex.SnakeInput.mono_δ _ (h.of_iso (toModuleCatHomologyIso S.X₂ n).symm)
  unfold δ
  infer_instance

-- `δ` is bijective when `Hⁿ(G, X₂) = Hⁿ⁺¹(G, X₂) = 0`.
theorem isIso_δ_of_isZero (n : ℕ)
    (h : IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n S.X₂)))
    (hs : IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj
      (continuousCohomology (n + 1) S.X₂))) :
    IsIso (δ hS n (n + 1) rfl) := by
  have : IsIso ((map_cochainsModuleCatFunctor_shortExact hS).δ n (n + 1) rfl) :=
    ShortComplex.SnakeInput.isIso_δ _ (h.of_iso (toModuleCatHomologyIso S.X₂ n).symm)
      (hs.of_iso (toModuleCatHomologyIso S.X₂ (n + 1)).symm)
  unfold δ
  infer_instance

end ContinuousCohomology
