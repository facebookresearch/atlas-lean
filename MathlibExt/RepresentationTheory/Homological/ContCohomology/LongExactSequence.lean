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
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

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
* `ContinuousCohomology.epi_δ_of_isZero`, `mono_δ_of_isZero`, `isIso_δ_of_isZero`;
* `ContinuousCohomology.zeroIso_inv_naturality`: naturality of Mathlib's identification
  `ContinuousCohomology.zeroIso` of `H⁰(G, A)` with the invariants `A^G`;
* `ContinuousCohomology.longExactSequence_exact`: exactness of the whole sequence
  `0 → X₁^G → X₂^G → X₃^G → H¹(G, X₁) → ⋯`, with degree `0` written as invariants.

Except for `toModuleCatHomologyIso` and the degree-zero declarations (`zeroIso_inv_naturality`,
`δ₀`, `invariantsShortComplex₃`, `invariantsShortComplex₁` and `longExactSequence_exact`), this
interface mirrors Mathlib's long exact sequence of group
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

-- Naturality of `zeroIso`, inverse form: `A^G → H⁰(G, A)` commutes with the maps induced by
-- `φ` on invariants and on `H⁰`.
@[reassoc]
lemma zeroIso_inv_naturality {A B : TopRep k G} (φ : A ⟶ B) :
    (invariantsFunctor k G).map φ ≫ (zeroIso B).inv = (zeroIso A).inv ≫ map (.id G) φ 0 := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← cancel_epi (π A 0)]
  simp only [zeroIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  have hπ (X : TopRep k G) : π X 0 = (homogeneousCochains X).isoHomologyπ₀.hom :=
    (HomologicalComplex.isoHomologyπ_hom ..).symm
  have hπ' (X : TopRep k G) :
      (homogeneousCochains X).homologyπ 0 = (homogeneousCochains X).isoHomologyπ₀.hom :=
    (HomologicalComplex.isoHomologyπ_hom ..).symm
  rw [hπ, hπ', Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  have key (X : TopRep k G) : (cocycles₀Iso X).hom ≫
      TopModuleCat.kerι ((homogeneousCochains X).d 0 1) = (homogeneousCochains X).iCycles 0 := by
    let K := homogeneousCochains X
    change (KernelFork.ofι (K.iCycles 0) (K.iCycles_d 0 1)).mapOfIsLimit
        (TopModuleCat.isLimitKer (K.d 0 1)) (𝟙 (Arrow.mk (K.d 0 1))) ≫
          TopModuleCat.kerι (K.d 0 1) = K.iCycles 0
    exact (KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)
  have hc := HomologicalComplex.cyclesMap_i (cochainsMap (.id G) φ) 0
  ext z
  have h1 := congr(((ConcreteCategory.hom $(key A)) z).1 1)
  have h2 := congr(((ConcreteCategory.hom $(key B))
    (ConcreteCategory.hom (HomologicalComplex.cyclesMap (cochainsMap (.id G) φ) 0) z)).1 1)
  have h3 := congr(((ConcreteCategory.hom $hc) z).1 1)
  simp only [ConcreteCategory.comp_apply] at h1 h2 h3 ⊢
  exact (congrArg φ.hom h1).trans (h3.symm.trans h2.symm)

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

-- The connecting map `X₃^G ⟶ H¹(G, X₁)` of underlying modules: `δ` in degree `0` after the
-- inverse of `zeroIso`.
noncomputable abbrev δ₀ :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj ((invariantsFunctor k G).obj S.X₃) ⟶
      (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology 1 S.X₁) :=
  (forget₂ (TopModuleCat k) (ModuleCat k)).map (zeroIso S.X₃).inv ≫ δ hS 0 1 rfl

-- The short complex `X₂^G ⟶ X₃^G ⟶ H¹(G, X₁)` of underlying modules.
noncomputable abbrev invariantsShortComplex₃ : ShortComplex (ModuleCat k) :=
  ShortComplex.mk ((forget₂ (TopModuleCat k) (ModuleCat k)).map ((invariantsFunctor k G).map S.g))
    (δ₀ hS) (by
      have h := (mapShortComplex₃ hS (rfl : 0 + 1 = 1)).zero
      dsimp only at h
      rw [δ₀, ← Category.assoc, ← Functor.map_comp, zeroIso_inv_naturality, Functor.map_comp,
        Category.assoc, h, comp_zero])

-- The short complex `X₃^G ⟶ H¹(G, X₁) ⟶ H¹(G, X₂)` of underlying modules.
noncomputable abbrev invariantsShortComplex₁ : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (δ₀ hS) ((forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) S.f 1)) (by
    have h := (mapShortComplex₁ hS (rfl : 0 + 1 = 1)).zero
    dsimp only at h
    rw [δ₀, Category.assoc, h, comp_zero])

/-- Let `G` be a locally compact topological group, `k` a ring with a topology, and
`0 → X₁ → X₂ → X₃ → 0` a short complex of topological representations of `G` over `k`, with
maps `α : X₁ → X₂` and `β : X₂ → X₃`, such that `α` is a topological embedding (it is injective
and the topology of `X₁` is induced by that of `X₂`), the complex is exact at `X₂`, `β` has a
continuous section `s : X₃ → X₂`, `β ∘ s = id`, not necessarily additive, and the action map
`G × X₂ → X₂` is jointly continuous (`TopRep.ContShortExact`). Write `X^G` for the `k`-module
of `G`-invariants of `X`, `Hⁿ(G, X)` for the underlying `k`-module of the `n`-th continuous
cohomology `continuousCohomology n X`, `δ : Hⁿ(G, X₃) → Hⁿ⁺¹(G, X₁)` for the connecting maps
`ContinuousCohomology.δ`, and `δ₀ : X₃^G → H¹(G, X₁)` for the connecting map in degree `0`
precomposed with the inverse of Mathlib's identification `ContinuousCohomology.zeroIso` of
`H⁰(G, X₃)` with `X₃^G`. Then the sequence

`0 → X₁^G → X₂^G → X₃^G → H¹(G, X₁) → H¹(G, X₂) → ⋯`
`⋯ → Hⁿ(G, X₁) → Hⁿ(G, X₂) → Hⁿ(G, X₃) → Hⁿ⁺¹(G, X₁) → ⋯`,

whose maps `X₁^G → X₂^G → X₃^G` are the restrictions of `α` and `β`, whose map
`X₃^G → H¹(G, X₁)` is `δ₀`, and whose other maps are the maps `δ` and those induced by `α` and
`β`, is exact: `X₁^G → X₂^G` is injective; the sequence is exact at `X₂^G`, at `X₃^G` and at
`H¹(G, X₁)`; and for every `n ≥ 1` it is exact at `Hⁿ(G, X₂)`, at `Hⁿ(G, X₃)` and at
`Hⁿ⁺¹(G, X₁)`.

This is Lemma (2.7.2) of Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed.,
electronic edition, version 2.3, Chapter II, §7, which takes `G` profinite and topological
`G`-modules; the statement for locally compact `G`, coefficients over a ring `k` with a
topology, and joint continuity asked only on `X₂`, is derived here. -/
theorem longExactSequence_exact :
    Function.Injective ((forget₂ (TopModuleCat k) (ModuleCat k)).map
      ((invariantsFunctor k G).map S.f)).hom ∧
    (S.map (invariantsFunctor k G ⋙ forget₂ (TopModuleCat k) (ModuleCat k))).Exact ∧
    (invariantsShortComplex₃ hS).Exact ∧ (invariantsShortComplex₁ hS).Exact ∧
    ∀ n : ℕ, (mapShortComplex₂ S (n + 1)).Exact ∧
      (mapShortComplex₃ hS (rfl : n + 1 + 1 = n + 2)).Exact ∧
      (mapShortComplex₁ hS (rfl : n + 1 + 1 = n + 2)).Exact := by
  refine ⟨fun x y h ↦ Subtype.ext (hS.isEmbedding_f.injective congr(($h).1)), ?_, ?_, ?_,
    fun n ↦ ⟨mapShortComplex₂_exact hS (n + 1), mapShortComplex₃_exact hS rfl,
      mapShortComplex₁_exact hS rfl⟩⟩
  · rw [ShortComplex.moduleCat_exact_iff]
    intro b hb
    obtain ⟨a, ha⟩ := hS.exact b.1 congr(($hb).1)
    refine ⟨⟨a, (ContRepresentation.mem_invariants a).2 fun g ↦ hS.isEmbedding_f.injective ?_⟩,
      Subtype.ext ha⟩
    exact (S.f.hom.isIntertwining g a).trans ((congrArg _ ha).trans
      (((ContRepresentation.mem_invariants _).1 b.2 g).trans ha.symm))
  · refine (ShortComplex.exact_iff_of_iso ?_).2 (mapShortComplex₃_exact hS (rfl : 0 + 1 = 1))
    exact ShortComplex.isoMk ((forget₂ (TopModuleCat k) (ModuleCat k)).mapIso (zeroIso S.X₂).symm)
      ((forget₂ (TopModuleCat k) (ModuleCat k)).mapIso (zeroIso S.X₃).symm) (Iso.refl _)
      (by
        simp only [Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp]
        exact (congrArg _ (zeroIso_inv_naturality S.g)).symm)
      (by simp [δ₀])
  · refine (ShortComplex.exact_iff_of_iso ?_).2 (mapShortComplex₁_exact hS (rfl : 0 + 1 = 1))
    exact ShortComplex.isoMk ((forget₂ (TopModuleCat k) (ModuleCat k)).mapIso (zeroIso S.X₃).symm)
      (Iso.refl _) (Iso.refl _) (by simp [δ₀]) (by simp)

end ContinuousCohomology
