/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ExpectedUtility.StandardLotteryCutoff
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-! # Tests for the cutoff at a discontinuous preference -/

open Convexity Set MathlibExt.Economics.ExpectedUtility
open scoped unitInterval

private abbrev Lottery := StdSimplex ℝ (Fin 3)
private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev binary (p : I) := standardLottery (0 : Fin 3) 2 p
private noncomputable abbrev middle : Lottery := .single 1

-- Rank by best mass plus half the middle mass; break primary ties by signed middle mass.
private noncomputable def rank (k : ℝ) (P : Lottery) : Lex (ℝ × ℝ) :=
  toLex (P.weights 0 + P.weights 1 / 2, k * P.weights 1)
private def pref (k : ℝ) (P Q : Lottery) : Prop := rank k Q ≤ rank k P

private theorem strict_iff (k : ℝ) (P Q : Lottery) : StrictPref (pref k) P Q ↔ rank k Q < rank k P :=
  ⟨fun h => lt_of_not_ge h.2, fun h => ⟨h.le, h.not_ge⟩⟩

private theorem binary_rank (k : ℝ) (p : I) : rank k (binary p) = toLex (p.val, 0) := by
  simp [binary, rank, standardLottery, mix_weights, StdSimplex.weights_single]

private theorem mid_rank (k : ℝ) : rank k middle = toLex ((1 / 2 : ℝ), k) := by
  simp [rank, middle, StdSimplex.weights_single]

private theorem half_cut (k : ℝ) : IsStandardLotteryCutoff (pref k) 0 1 2 half := by
  constructor
  · intro p hp
    rw [strict_iff, binary_rank, mid_rank, Prod.Lex.toLex_lt_toLex]
    exact Or.inl hp
  · intro p hp
    rw [strict_iff, binary_rank, mid_rank, Prod.Lex.toLex_lt_toLex]
    exact Or.inl hp

-- The constructed supremum is 1/2 for every tie-breaker, and no other separator works.
example (k : ℝ) :
    sSup (lowerMixtureContour (StrictPref (pref k)) (.single 0) (.single 2) middle) = 1 / 2 ∧
    ∀ p, IsStandardLotteryCutoff (pref k) 0 1 2 p ↔ p = half := by
  have hR : IsPreferenceRelation (pref k) := ⟨fun _ _ => le_total _ _, fun _ _ _ h h' => h'.trans h⟩
  have hb : StrictPref (pref k) (.single 0) middle := by
    rw [strict_iff, mid_rank]
    apply Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
    norm_num [rank, StdSimplex.weights_single, Finsupp.single_apply]
  have hw : StrictPref (pref k) middle (.single 2) := by
    rw [strict_iff, mid_rank]
    apply Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
    norm_num [rank, StdSimplex.weights_single, Finsupp.single_apply]
  obtain ⟨p, hp, _, hsep⟩ := exists_unique_standard_lottery_cutoff hR 0 1 2 hb hw (by
    intro a b hab
    rw [strict_iff, binary_rank, binary_rank, Prod.Lex.toLex_lt_toLex]
    exact Or.inl hab)
  have he := (hsep half).mp (half_cut k)
  subst p
  exact ⟨hp.symm, hsep⟩

-- At the same cutoff all three rankings occur. For a nonzero tie-breaker there is no
-- indifference to the middle prize anywhere on the binary segment.
example (k : ℝ) :
    (StrictPref (pref k) middle (binary half) ↔ 0 < k) ∧
    (StrictPref (pref k) (binary half) middle ↔ k < 0) ∧
    (∀ p, (pref k middle (binary p) ∧ pref k (binary p) middle) ↔ p = half ∧ k = 0) := by
  refine ⟨?_, ?_, fun p => ?_⟩
  · simp [strict_iff, mid_rank, binary_rank, Prod.Lex.toLex_lt_toLex, half]
  · simp [strict_iff, mid_rank, binary_rank, Prod.Lex.toLex_lt_toLex, half]
  · change (_ ≤ _ ∧ _ ≤ _) ↔ _
    rw [le_antisymm_iff.symm, binary_rank, mid_rank]
    change (p.val, (0 : ℝ)) = (1 / 2, k) ↔ _
    simp [Prod.ext_iff, Subtype.ext_iff, half, eq_comm (a := (0 : ℝ))]

-- With positive tie-breaking, the upper mixture contour is (1/2,1]: it omits its limit at 1/2.
example {k : ℝ} (hk : 0 < k) : ¬ SatisfiesMixtureContinuity (pref k) := by
  let H := upperMixtureContour (pref k) (.single 0) (.single 2) middle
  have he : H = Ioc (1 / 2 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨h0, h1, h⟩
      change rank k middle ≤ rank k (binary ⟨x, h0, h1⟩) at h
      rw [mid_rank, binary_rank, Prod.Lex.toLex_le_toLex] at h
      exact ⟨h.resolve_right (fun hh => hk.not_ge hh.2), h1⟩
    · rintro ⟨hx, h1⟩
      have h0 : 0 ≤ x := by linarith
      refine ⟨h0, h1, ?_⟩
      change rank k middle ≤ rank k (binary ⟨x, h0, h1⟩)
      rw [mid_rank, binary_rank, Prod.Lex.toLex_le_toLex]
      exact Or.inl hx
  intro hcont
  have hc : IsClosed H := (hcont (.single 0) (.single 2) middle).1
  rw [he] at hc
  have h := hc.closure_eq
  rw [closure_Ioc (by norm_num : (1 / 2 : ℝ) ≠ 1)] at h
  have hm : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [h] at hm
  exact (lt_irrefl _) hm.1
