/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyDegreewiseSplitExtension
public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveProjectionCorrection
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Projective corrections of a prescribed inclusion

Let `S,T` be short complexes of nonnegative chain complexes in an abelian
category. Suppose `T` is exact with monic first map, the terms of `S.X₁`
are projective, and the source inclusion `S.f` has degreewise retractions.
Start with three comparison maps whose projection square already commutes.

The inclusion defect `S.f ≫ a₂ - a₁ ≫ T.f` vanishes after `T.g`, so native
exactness factors it through `T.f`. Compatible augmentations over a monic
degree-zero object map force the factor to vanish after the target's
quasi-isomorphic left augmentation. Its projective comparison null homotopy
extends along the degreewise split source inclusion. Subtracting that
extended boundary, followed by `T.f`, corrects the inclusion square while
preserving the projection square and every degree-zero augmentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let `S,T` be short complexes of nonnegative chain complexes in an abelian
category. Assume `T` is exact with monic inclusion and all terms of `S.X₁`
are projective. Suppose `S.f` has degreewise retractions `r_n`.

For maps `a₁,a₂,a₃` with the correct projection square, factor the inclusion
defect `S.f ≫ a₂ - a₁ ≫ T.f` through the target kernel. Let
`ρ : T.X₁ → Y[0]` be a quasi-isomorphism and let `τ : T.X₂ → Z[0]` be an
augmentation compatible with `ρ` over `m : Y → Z`, whose degree-zero map is
monic. Suppose the two maps composing to this inclusion square have the
specified compatible augmentations. Their defect then composes to zero with
`τ`, so the middle map can be corrected to satisfy both strict squares. It
remains homotopic to `a₂` and preserves any given augmentation
`q : T.X₂ → W[0]`. No target injectivity is assumed. -/
theorem exists_inclusion_correction
    (S T : ShortComplex (ChainComplex C ℕ)) (hT : T.Exact) [Mono T.f]
    [∀ n, Projective (S.X₁.X n)] {X Y Z W : C}
    (r : ∀ n, S.X₂.X n ⟶ S.X₁.X n)
    (hr : ∀ n, S.f.f n ≫ r n = 𝟙 (S.X₁.X n))
    (a₁ : S.X₁ ⟶ T.X₁) (a₂ : S.X₂ ⟶ T.X₂) (a₃ : S.X₃ ⟶ T.X₃)
    (hp : a₂ ≫ T.g = S.g ≫ a₃)
    (ρ : T.X₁ ⟶ (single₀ C).obj Y) [QuasiIso ρ]
    (m : Y ⟶ Z) [Mono ((single₀ C).map m)]
    (τ : T.X₂ ⟶ (single₀ C).obj Z)
    (hτ : T.f ≫ τ = ρ ≫ (single₀ C).map m)
    (q : T.X₂ ⟶ (single₀ C).obj W)
    (ε : S.X₁ ⟶ (single₀ C).obj X) (u : X ⟶ Y) (v : X ⟶ Z)
    (hleft : a₁ ≫ ρ = ε ≫ (single₀ C).map u)
    (hmiddle : (S.f ≫ a₂) ≫ τ = ε ≫ (single₀ C).map v)
    (hobject : v = u ≫ m) :
    ∃ a₂' : S.X₂ ⟶ T.X₂,
      S.f ≫ a₂' = a₁ ≫ T.f ∧ a₂' ≫ T.g = S.g ≫ a₃ ∧
      Nonempty (Homotopy a₂ a₂') ∧ a₂' ≫ q = a₂ ≫ q := by
  let d : S.X₁ ⟶ T.X₂ := S.f ≫ a₂ - a₁ ≫ T.f
  have hdg : d ≫ T.g = 0 := by
    have hl : (S.f ≫ a₂) ≫ T.g = 0 := by
      rw [Category.assoc, hp, ← Category.assoc, S.zero, zero_comp]
    have hr : (a₁ ≫ T.f) ≫ T.g = 0 := by
      rw [Category.assoc, T.zero, comp_zero]
    dsimp only [d]
    rw [Preadditive.sub_comp, hl, hr, sub_self]
  let k : S.X₁ ⟶ T.X₁ := hT.lift d hdg
  have hk : k ≫ T.f = d := hT.lift_f d hdg
  have hdτ : d ≫ τ = 0 := by
    have hright : (a₁ ≫ T.f) ≫ τ = ε ≫ (single₀ C).map v := by
      calc
        (a₁ ≫ T.f) ≫ τ = a₁ ≫ (ρ ≫ (single₀ C).map m) := by
          rw [Category.assoc, hτ]
        _ = (ε ≫ (single₀ C).map u) ≫ (single₀ C).map m := by
          rw [← Category.assoc, hleft]
        _ = ε ≫ (single₀ C).map v := by
          rw [Category.assoc, ← Functor.map_comp, ← hobject]
    dsimp only [d]
    rw [Preadditive.sub_comp, hmiddle, hright, sub_self]
  have hkρ : k ≫ ρ = 0 := by
    apply (cancel_mono ((single₀ C).map m)).1
    calc
      (k ≫ ρ) ≫ (single₀ C).map m = k ≫ (T.f ≫ τ) := by
        rw [Category.assoc, hτ]
      _ = d ≫ τ := by rw [← Category.assoc, hk]
      _ = 0 := hdτ
      _ = (0 : S.X₁ ⟶ (single₀ C).obj Y) ≫ (single₀ C).map m :=
        (CategoryTheory.Limits.zero_comp).symm
  let hzero : Homotopy k 0 :=
    projectiveHomotopyOfCompQuasiIso ρ inferInstance k 0
      (hkρ.trans (CategoryTheory.Limits.zero_comp).symm)
  let c : S.X₂ ⟶ T.X₂ := hzero.extendNullHomotopicMap r ≫ T.f
  have hfc : S.f ≫ c = d := by
    dsimp only [c]
    rw [← Category.assoc, Homotopy.comp_extendNullHomotopicMap hzero S.f r hr, hk]
  have hcg : c ≫ T.g = 0 := by
    dsimp only [c]
    rw [Category.assoc, T.zero, comp_zero]
  let a₂' : S.X₂ ⟶ T.X₂ := a₂ - c
  have hi : S.f ≫ a₂' = a₁ ≫ T.f := by
    change S.f ≫ (a₂ - c) = a₁ ≫ T.f
    rw [Preadditive.comp_sub, hfc]
    dsimp only [d]
    abel
  have hproj : a₂' ≫ T.g = S.g ≫ a₃ := by
    change (a₂ - c) ≫ T.g = S.g ≫ a₃
    rw [Preadditive.sub_comp, hcg, sub_zero, hp]
  let hc0 : Homotopy c 0 :=
    ((hzero.extendedNullHomotopy r).compRight T.f).trans
      (Homotopy.ofEq CategoryTheory.Limits.zero_comp)
  have he : a₂ - a₂' = c := by dsimp only [a₂']; abel
  let hdiff : Homotopy (a₂ - a₂') 0 := (Homotopy.ofEq he).trans hc0
  let ha : Homotopy a₂ a₂' := Homotopy.equivSubZero.symm hdiff
  have haug : a₂' ≫ q = a₂ ≫ q :=
    eq_of_homotopy_toSingleZero (ha.compRight q).symm
  exact ⟨a₂', hi, hproj, ⟨ha⟩, haug⟩

end ChainComplex
