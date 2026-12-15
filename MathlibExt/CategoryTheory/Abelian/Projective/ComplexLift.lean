/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Abelian/Projective/Resolution.lean` (Mathlib):
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Markus Himmel, Kim Morrison, Jakob von Raumer, Joël Riou
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Lifting projective-term sources to exact augmented targets

A chain complex with projective terms and an augmentation to `Y` maps to
an exact augmented target resolving `Z`, over any morphism `Y ⟶ Z`.
The target terms need not be projective. The construction uses its
augmentation epimorphism and its exact rows only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {Y Z : C}

private def liftAugmentedFZero (f : Y ⟶ Z) (K L : ChainComplex C ℕ)
    (ε : K ⟶ (single₀ C).obj Y) (ρ : L ⟶ (single₀ C).obj Z)
    [Epi (ρ.f 0)] (hK : ∀ n, Projective (K.X n)) : K.X 0 ⟶ L.X 0 := by
  have : Projective (K.X 0) := hK 0
  exact Projective.factorThru (ε.f 0 ≫ ((single₀ C).map f).f 0) (ρ.f 0)

private theorem liftAugmentedFZero_comp (f : Y ⟶ Z) (K L : ChainComplex C ℕ)
    (ε : K ⟶ (single₀ C).obj Y) (ρ : L ⟶ (single₀ C).obj Z)
    [Epi (ρ.f 0)] (hK : ∀ n, Projective (K.X n)) :
    liftAugmentedFZero f K L ε ρ hK ≫ ρ.f 0 = ε.f 0 ≫ f := by
  have : Projective (K.X 0) := hK 0
  change Projective.factorThru (ε.f 0 ≫ ((single₀ C).map f).f 0) (ρ.f 0) ≫ ρ.f 0 = _
  rw [Projective.factorThru_comp, single₀_map_f_zero]
  rfl

private def liftAugmentedFOne (f : Y ⟶ Z) (K L : ChainComplex C ℕ)
    (ε : K ⟶ (single₀ C).obj Y) (ρ : L ⟶ (single₀ C).obj Z)
    [Epi (ρ.f 0)] (hK : ∀ n, Projective (K.X n))
    (h₀ : (ShortComplex.mk (L.d 1 0) (ρ.f 0) (by
      rw [← ρ.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])).Exact) :
    K.X 1 ⟶ L.X 1 := by
  have : Projective (K.X 1) := hK 1
  let g : K.X 1 ⟶ L.X 0 := K.d 1 0 ≫ liftAugmentedFZero f K L ε ρ hK
  have hg : g ≫ ρ.f 0 = 0 := by
    have : Projective (K.X 0) := hK 0
    dsimp only [g, liftAugmentedFZero]
    rw [Category.assoc, Projective.factorThru_comp]
    have hε : K.d 1 0 ≫ ε.f 0 = 0 := by
      rw [← ε.comm 1 0, HomologicalComplex.single_obj_d, comp_zero]
    rw [← Category.assoc, hε, zero_comp]
  exact h₀.liftFromProjective g hg

private theorem liftAugmentedFOne_comm (f : Y ⟶ Z) (K L : ChainComplex C ℕ)
    (ε : K ⟶ (single₀ C).obj Y) (ρ : L ⟶ (single₀ C).obj Z)
    [Epi (ρ.f 0)] (hK : ∀ n, Projective (K.X n))
    (h₀ : (ShortComplex.mk (L.d 1 0) (ρ.f 0) (by
      rw [← ρ.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])).Exact) :
    liftAugmentedFOne f K L ε ρ hK h₀ ≫ L.d 1 0 =
      K.d 1 0 ≫ liftAugmentedFZero f K L ε ρ hK := by
  have : Projective (K.X 1) := hK 1
  exact h₀.liftFromProjective_comp _ _

private def liftAugmentedFSucc (K L : ChainComplex C ℕ)
    (hK : ∀ n, Projective (K.X n))
    (hS : ∀ n, (ShortComplex.mk (L.d (n + 2) (n + 1)) (L.d (n + 1) n)
      (L.d_comp_d (n + 2) (n + 1) n)).Exact)
    (n : ℕ) (g : K.X n ⟶ L.X n) (g' : K.X (n + 1) ⟶ L.X (n + 1))
    (w : g' ≫ L.d (n + 1) n = K.d (n + 1) n ≫ g) :
    Σ' g'' : K.X (n + 2) ⟶ L.X (n + 2),
      g'' ≫ L.d (n + 2) (n + 1) = K.d (n + 2) (n + 1) ≫ g' := by
  have : Projective (K.X (n + 2)) := hK (n + 2)
  let t : K.X (n + 2) ⟶ L.X (n + 1) := K.d (n + 2) (n + 1) ≫ g'
  have ht : t ≫ L.d (n + 1) n = 0 := by
    dsimp only [t]
    rw [Category.assoc, w, ← Category.assoc, K.d_comp_d, zero_comp]
  exact ⟨(hS n).liftFromProjective t ht, (hS n).liftFromProjective_comp t ht⟩

/-- Let `C` be abelian, let `K,L` be chain complexes indexed by `ℕ`, and let
`ε : K → Y[0]` and `ρ : L → Z[0]` be augmentations. Assume every `K_n` is
projective, `ρ₀` is epimorphic, and the rows `L₁ → L₀ → Z` and
`L_(n+2) → L_(n+1) → L_n` are exact for every `n`.

For `f : Y → Z`, construct the chain map by `ChainComplex.mkHom`. Its degree-zero
component is `Projective.factorThru (ε₀ ≫ f) ρ₀`. Its degree-one component lifts
`K.d 1 0 ≫ a₀` through the augmentation row using `h₀.liftFromProjective`; the
component in degree `n+2` lifts `K.d (n+2) (n+1) ≫ a_(n+1)` through the row `hS n`
using `liftFromProjective`. These lifts satisfy the chain equations. No
projectivity of the target terms is required. -/
@[no_expose]
def liftToAugmentedExact (f : Y ⟶ Z) (K L : ChainComplex C ℕ)
    (ε : K ⟶ (single₀ C).obj Y) (ρ : L ⟶ (single₀ C).obj Z)
    [Epi (ρ.f 0)] (hK : ∀ n, Projective (K.X n))
    (h₀ : (ShortComplex.mk (L.d 1 0) (ρ.f 0) (by
      rw [← ρ.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])).Exact)
    (hS : ∀ n, (ShortComplex.mk (L.d (n + 2) (n + 1)) (L.d (n + 1) n)
      (L.d_comp_d (n + 2) (n + 1) n)).Exact) : K ⟶ L :=
  ChainComplex.mkHom K L
    (liftAugmentedFZero f K L ε ρ hK)
    (liftAugmentedFOne f K L ε ρ hK h₀)
    (liftAugmentedFOne_comm f K L ε ρ hK h₀)
    (fun n p ↦ liftAugmentedFSucc K L hK hS n p.1 p.2.1 p.2.2)

/-- Let `C` be abelian, let `K,L` be `ℕ`-indexed chain complexes, and let
`ε : K → Y[0]` and `ρ : L → Z[0]` be augmentations. Suppose every `K_n` is
projective, `ρ₀` is epimorphic, the augmentation row `L₁ → L₀ → Z` is exact,
and every row `L_(n+2) → L_(n+1) → L_n` is exact. For any `f : Y → Z`, the
constructed map `a = liftToAugmentedExact f K L ε ρ hK h₀ hS` satisfies
`a₀ ≫ ρ₀ = ε₀ ≫ f`. -/
@[reassoc (attr := simp)]
theorem liftToAugmentedExact_f_zero_comp (f : Y ⟶ Z) (K L : ChainComplex C ℕ)
    (ε : K ⟶ (single₀ C).obj Y) (ρ : L ⟶ (single₀ C).obj Z)
    [Epi (ρ.f 0)] (hK : ∀ n, Projective (K.X n))
    (h₀ : (ShortComplex.mk (L.d 1 0) (ρ.f 0) (by
      rw [← ρ.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])).Exact)
    (hS : ∀ n, (ShortComplex.mk (L.d (n + 2) (n + 1)) (L.d (n + 1) n)
      (L.d_comp_d (n + 2) (n + 1) n)).Exact) :
    (liftToAugmentedExact f K L ε ρ hK h₀ hS).f 0 ≫ ρ.f 0 = ε.f 0 ≫ f := by
  rw [liftToAugmentedExact, ChainComplex.mkHom_f_0]
  exact liftAugmentedFZero_comp f K L ε ρ hK

/-- Let `C` be abelian, let `K,L` be `ℕ`-indexed chain complexes, and let
`ε : K → Y[0]` and `ρ : L → Z[0]` be augmentations. Assume every `K_n` is
projective, `ρ₀` is epimorphic, the augmentation row `L₁ → L₀ → Z` is exact,
and every row `L_(n+2) → L_(n+1) → L_n` is exact. For `f : Y → Z`, the chain
map `a = liftToAugmentedExact f K L ε ρ hK h₀ hS` satisfies
`a ≫ ρ = ε ≫ (single₀ C).map f`. -/
@[reassoc (attr := simp)]
theorem liftToAugmentedExact_commutes (f : Y ⟶ Z) (K L : ChainComplex C ℕ)
    (ε : K ⟶ (single₀ C).obj Y) (ρ : L ⟶ (single₀ C).obj Z)
    [Epi (ρ.f 0)] (hK : ∀ n, Projective (K.X n))
    (h₀ : (ShortComplex.mk (L.d 1 0) (ρ.f 0) (by
      rw [← ρ.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])).Exact)
    (hS : ∀ n, (ShortComplex.mk (L.d (n + 2) (n + 1)) (L.d (n + 1) n)
      (L.d_comp_d (n + 2) (n + 1) n)).Exact) :
    liftToAugmentedExact f K L ε ρ hK h₀ hS ≫ ρ = ε ≫ (single₀ C).map f := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
    have : Projective (K.X 0) := hK 0
    simp only [HomologicalComplex.comp_f]
    rw [liftToAugmentedExact, ChainComplex.mkHom_f_0]
    dsimp only [liftAugmentedFZero]
    exact Projective.factorThru_comp _ _
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z
      (n + 1) (by omega)).eq_of_tgt _ _

end ChainComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {Y Z : C}

/-- Let `C` be abelian, let `K` be an `ℕ`-indexed chain complex with projective
terms, let `ε : K → Y[0]` be an augmentation, and let `Q` be a projective
resolution of `Z`. For `f : Y → Z`, define the chain map by
`ChainComplex.liftToAugmentedExact f K Q.complex ε Q.π hK Q.exact₀ Q.exact_succ`.
The resolution supplies the epimorphism `Q.π₀` and the exact augmentation and
successor rows; the construction uses these properties, not target-term
projectivity. No exactness of the source complex is assumed. -/
@[no_expose]
def liftFromComplex (f : Y ⟶ Z) (K : ChainComplex C ℕ)
    (ε : K ⟶ (ChainComplex.single₀ C).obj Y) (Q : ProjectiveResolution Z)
    (hK : ∀ n, Projective (K.X n)) : K ⟶ Q.complex :=
  ChainComplex.liftToAugmentedExact f K Q.complex ε Q.π hK Q.exact₀ Q.exact_succ

/-- Let `C` be abelian, let `K` be an `ℕ`-indexed chain complex with projective
terms, let `ε : K → Y[0]` be an augmentation, and let `Q` be a projective
resolution of `Z`. Its augmentation `Q.π₀` is epimorphic and its augmentation
and successor rows are exact. For `f : Y → Z`, the map
`a = liftFromComplex f K ε Q hK` satisfies `a₀ ≫ Q.π₀ = ε₀ ≫ f`. -/
@[reassoc (attr := simp)]
theorem liftFromComplex_f_zero_comp (f : Y ⟶ Z) (K : ChainComplex C ℕ)
    (ε : K ⟶ (ChainComplex.single₀ C).obj Y) (Q : ProjectiveResolution Z)
    (hK : ∀ n, Projective (K.X n)) :
    (liftFromComplex f K ε Q hK).f 0 ≫ Q.π.f 0 = ε.f 0 ≫ f :=
  ChainComplex.liftToAugmentedExact_f_zero_comp f K Q.complex ε Q.π hK Q.exact₀ Q.exact_succ

/-- Let `C` be abelian, let `K` be an `ℕ`-indexed chain complex with projective
terms, let `ε : K → Y[0]` be an augmentation, and let `Q` be a projective
resolution of `Z`. The target resolution supplies an epimorphic augmentation
and exact augmentation and successor rows. For `f : Y → Z`, the constructed
map `a = liftFromComplex f K ε Q hK` satisfies
`a ≫ Q.π = ε ≫ (ChainComplex.single₀ C).map f`. -/
@[reassoc (attr := simp)]
theorem liftFromComplex_commutes (f : Y ⟶ Z) (K : ChainComplex C ℕ)
    (ε : K ⟶ (ChainComplex.single₀ C).obj Y) (Q : ProjectiveResolution Z)
    (hK : ∀ n, Projective (K.X n)) :
    liftFromComplex f K ε Q hK ≫ Q.π = ε ≫ (ChainComplex.single₀ C).map f :=
  ChainComplex.liftToAugmentedExact_commutes f K Q.complex ε Q.π hK Q.exact₀ Q.exact_succ

end CategoryTheory.ProjectiveResolution
