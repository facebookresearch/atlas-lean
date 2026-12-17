/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartComposition

/-! # Coherence of finite changes of the native infinity starting page

The unit and associative composition diagrams use the actual constructed
infinity comparisons. Their equality maps only normalize the original finite
offsets. Both directions of a two-step reader roundtrip are identities, and
three-step comparisons retain every original native spectral-sequence morphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Equal offsets preserve the actual infinity-cycle restart map. -/
@[reassoc]
theorem nativeRestartInfinityCyclesMap_eqOfOffsetEq
    (E : SpectralSequence C c r₀) (pq : κ) {N M : ℕ} (h : N = M) :
    nativeRestartInfinityCyclesMap E pq N ≫
        eqToHom (nativeRestartOffsetCyclesEq E pq h) =
      nativeRestartInfinityCyclesMap E pq M := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]

/-- Equal offsets preserve the actual constructed infinity comparison isomorphism. -/
theorem nativeInfinityRestrictStartIso_eqOfOffsetEq
    (E : SpectralSequence C c r₀) (pq : κ) {N M : ℕ} (h : N = M) :
    nativeInfinityRestrictStartIso E pq N ≪≫
        eqToIso (nativeRestartOffsetPageEq E pq h) =
      nativeInfinityRestrictStartIso E pq M := by
  cases h
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]

/-- The left unit diagram uses the original zero-offset identity quotient chart. -/
@[reassoc]
theorem nativeInfinityRestart_left_unit (E : SpectralSequence C c r₀)
    (pq : κ) (N : ℕ) :
    eqToHom (nativeRestartZeroPageEq E pq) ≫
        (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (0 : ℕ)) (by omega)) pq N).hom ≫
            eqToHom (nativeRestartAddPageEq E pq 0 N) =
      (nativeInfinityRestrictStartIso E pq N).hom := by
  simpa only [nativeInfinityRestrictStartIso_zero_hom, Nat.zero_add] using
    nativeInfinityRestrictStartIso_trans_hom E pq 0 N

/-- The right unit diagram uses the original zero-offset identity on the restarted quotient. -/
@[reassoc]
theorem nativeInfinityRestart_right_unit (E : SpectralSequence C c r₀)
    (pq : κ) (N : ℕ) :
    (nativeInfinityRestrictStartIso E pq N).hom ≫
        eqToHom (nativeRestartZeroPageEq
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq) ≫
            eqToHom (nativeRestartAddPageEq E pq N 0) =
      (nativeInfinityRestrictStartIso E pq N).hom := by
  simpa only [nativeInfinityRestrictStartIso_zero_hom, Nat.add_zero] using
    nativeInfinityRestrictStartIso_trans_hom E pq N 0

/-- Forward comparison through two original finite changes followed by the direct
inverse reader recovers the original infinity quotient. -/
@[reassoc]
theorem nativeInfinityRestart_two_step_roundtrip
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
            eqToHom (nativeRestartAddPageEq E pq N M) ≫
              (nativeInfinityRestrictStartIso E pq (N + M)).inv = 𝟙 _ := by
  rw [nativeInfinityRestrictStartIso_trans_hom_assoc, Iso.hom_inv_id]

/-- The direct inverse followed by the original two-step comparison recovers
the final original infinity quotient too. -/
@[reassoc]
theorem nativeInfinityRestart_two_step_inverse_roundtrip
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    (nativeInfinityRestrictStartIso E pq (N + M)).inv ≫
        (nativeInfinityRestrictStartIso E pq N).hom ≫
          (nativeInfinityRestrictStartIso
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
              eqToHom (nativeRestartAddPageEq E pq N M) = 𝟙 _ := by
  rw [nativeInfinityRestrictStartIso_trans_hom, Iso.inv_hom_id]

/-- Three successive finite changes have the original summed-offset quotient object. -/
theorem nativeRestartTriplePageEq (E : SpectralSequence C c r₀)
    (pq : κ) (N M L : ℕ) :
    nativeInfinityPage
      (((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
        (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)).restrictStart
          (r₁ := ((r₀ + (N : ℤ)) + (M : ℤ)) + (L : ℤ)) (by omega)) pq =
      nativeInfinityPage
        (E.restrictStart (r₁ := r₀ + (((N + M) + L : ℕ) : ℤ)) (by omega)) pq := by
  simp only [Nat.cast_add, add_assoc, restrictStart_trans]

/-- Three actual finite-start comparisons compose to the original direct comparison. -/
@[reassoc]
theorem nativeInfinityRestart_three_step_hom (E : SpectralSequence C c r₀)
    (pq : κ) (N M L : ℕ) :
    (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
            (nativeInfinityRestrictStartIso
              ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
                (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq L).hom ≫
                  eqToHom (nativeRestartTriplePageEq E pq N M L) =
      (nativeInfinityRestrictStartIso E pq ((N + M) + L)).hom := by
  have h₁ := nativeInfinityRestrictStartIso_trans_hom E pq N M
  have h₂ := nativeInfinityRestrictStartIso_trans_hom E pq (N + M) L
  simp only [Nat.cast_add, add_assoc, restrictStart_trans, eqToHom_refl,
    Category.comp_id] at h₁ h₂ ⊢
  rw [← Category.assoc, h₁]
  exact h₂

/-- The two associative groupings of finite changes give the same actual infinity isomorphism. -/
theorem nativeInfinityRestart_associativity (E : SpectralSequence C c r₀)
    (pq : κ) (N M L : ℕ) :
    (nativeInfinityRestrictStartIso E pq (N + M) ≪≫
      nativeInfinityRestrictStartIso
        (E.restrictStart (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega)) pq L ≪≫
          eqToIso (nativeRestartAddPageEq E pq (N + M) L)) ≪≫
            eqToIso (nativeRestartOffsetPageEq E pq (Nat.add_assoc N M L)) =
      nativeInfinityRestrictStartIso E pq N ≪≫
        nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq (M + L) ≪≫
            eqToIso (nativeRestartAddPageEq E pq N (M + L)) := by
  rw [nativeInfinityRestrictStartIso_trans, nativeInfinityRestrictStartIso_trans]
  exact nativeInfinityRestrictStartIso_eqOfOffsetEq E pq (Nat.add_assoc N M L)

/-- Three actual finite changes retain the full naturality square
of an arbitrary native morphism. -/
@[reassoc]
theorem nativeInfinityRestart_three_step_naturality
    {E F : SpectralSequence C c r₀} (φ : E ⟶ F) (pq : κ) (N M L : ℕ) :
    nativeInfinityMap φ pq ≫
        (nativeInfinityRestrictStartIso F pq N).hom ≫
          (nativeInfinityRestrictStartIso
            (F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
              (nativeInfinityRestrictStartIso
                ((F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
                  (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq L).hom ≫
                    eqToHom (nativeRestartTriplePageEq F pq N M L) =
      (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
            (nativeInfinityRestrictStartIso
              ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
                (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq L).hom ≫
                  eqToHom (nativeRestartTriplePageEq E pq N M L) ≫
                    nativeInfinityMap
                      (restrictStartMap
                        (r₁ := r₀ + (((N + M) + L : ℕ) : ℤ)) φ (by omega)) pq := by
  rw [nativeInfinityRestart_three_step_hom, nativeInfinityRestart_three_step_hom_assoc,
    nativeInfinityRestrictStartIso_naturality]

end CategoryTheory.SpectralSequence

