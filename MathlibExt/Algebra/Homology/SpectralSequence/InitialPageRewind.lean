/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower

/-!
# Rewinding initial-page projections

When every incoming differential at a fixed position vanishes, the native
inverse page maps rewind each page term into the initial term. Their finite
composites preserve the original initial-stage inclusions. A map annihilated
by one such composite consequently vanishes on genuine infinite cycles.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence

open Limits HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The finite composite of the original inverse page maps at a position
with zero incoming differentials. -/
def initialPageRewind (S : SpectralSequence C c r₀) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (r₀ + (k : ℤ)) (by omega)).sc i).f = 0) : ∀ k : ℕ,
    (S.page (r₀ + (k : ℤ)) (by omega)).X i ⟶
      (S.page (r₀ + ((0 : ℕ) : ℤ)) (by omega)).X i
  | 0 => 𝟙 _
  | k + 1 =>
      S.inversePageOfIncomingZero (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) i
        (by omega) (by omega) (hin k) ≫ initialPageRewind S i hin k

variable (S : SpectralSequence C c r₀) (i : κ)
  (hin : ∀ k : ℕ, ((S.page (r₀ + (k : ℤ)) (by omega)).sc i).f = 0)

/-- Rewinding the original stage projection gives its inclusion in the
initial page, with the same native pullback maps. -/
theorem initialPageStage_proj_rewind (k : ℕ) :
    (initialPageStage S i k).proj ≫ initialPageRewind S i hin k =
      (initialPageStage S i k).incl := by
  induction k with
  | zero => simp only [initialPageStage, initialPageRewind, Category.comp_id]
  | succ k ih =>
      let s := initialPageStage S i k
      let t := initialPageStage S i (k + 1)
      let j := (S.page (r₀ + (k : ℤ)) (by omega)).iCycles i
      let ρ := S.inversePageOfIncomingZero (r₀ + (k : ℤ))
        (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega) (hin k)
      have hproj : t.proj ≫ ρ = pullback.fst s.proj j ≫ s.proj := by
        change (pullback.snd s.proj j ≫
          (S.page (r₀ + (k : ℤ)) (by omega)).homologyπ i ≫
          (S.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) i
            (by omega) (by omega)).hom) ≫ ρ = _
        rw [Category.assoc, Category.assoc,
          S.homologyπ_iso_inversePageOfIncomingZero
            (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) i
            (by omega) (by omega) (hin k)]
        exact (pullback.condition s.proj j).symm
      change t.proj ≫ (ρ ≫ initialPageRewind S i hin k) =
        pullback.fst s.proj j ≫ s.incl
      rw [← Category.assoc, hproj, Category.assoc, ih]

/-- A map annihilated by a finite rewind is annihilated by the original
stage inclusion. -/
theorem initialPageStage_incl_comp_eq_zero_of_rewind {Y : C}
    (f : (S.page (r₀ + ((0 : ℕ) : ℤ)) (by omega)).X i ⟶ Y) (k : ℕ)
    (hf : initialPageRewind S i hin k ≫ f = 0) :
    (initialPageStage S i k).incl ≫ f = 0 := by
  rw [← initialPageStage_proj_rewind S i hin k, Category.assoc, hf, comp_zero]

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- A map annihilated by one finite rewind vanishes on the actual
intersection of initial-page cycles. -/
theorem initialPageCyclesInfinity_arrow_comp_eq_zero_of_rewind {Y : C}
    (f : (S.page (r₀ + ((0 : ℕ) : ℤ)) (by omega)).X i ⟶ Y) (k : ℕ)
    (hf : initialPageRewind S i hin k ≫ f = 0) :
    (initialPageCyclesInfinity S i).arrow ≫ f = 0 := by
  letI : Mono (initialPageStage S i k).incl := (initialPageStage S i k).mono_incl
  have hle : initialPageCyclesInfinity S i ≤ Subobject.mk (initialPageStage S i k).incl :=
    iInf_le (fun l => initialPageCycleSubobject S i l) k
  let u := Subobject.ofLEMk (initialPageCyclesInfinity S i) (initialPageStage S i k).incl hle
  have hu : u ≫ (initialPageStage S i k).incl = (initialPageCyclesInfinity S i).arrow :=
    Subobject.ofLEMk_comp hle
  rw [← hu, Category.assoc,
    initialPageStage_incl_comp_eq_zero_of_rewind S i hin f k hf, comp_zero]

end CategoryTheory.SpectralSequence
