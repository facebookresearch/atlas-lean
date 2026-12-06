/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset


/-!
# Fractional parts of sums of Catalan-number reciprocals

The definitions retain the wanted interface. The theorem separates the exceptional interval
`(1, 1)` from intervals starting at least at `2`, whose sums lie strictly between `0` and `1`.
The Catalan growth estimate bounds finite tails and separates starting indices; positivity
separates endpoints with the same starting index.

Source: OEIS A000108, comment by Zhi-Wei Sun (24 Sep 2015), https://oeis.org/A000108;
formal-conjectures OEIS/108.lean, catalanReciprocalSum_fracPart_inj,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/108.lean;
public WIP formal proof (fork),
https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/108.wip.lean#L255;
G. Tsoukalas et al., Advancing Mathematics Research with AI-Driven Formal Proof Search,
arXiv:2605.22763v2, https://arxiv.org/abs/2605.22763. Moved from
`OpenConjectures/NumberTheory/OeisA000108`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA000108Wanted

/-! Source record `FC-OeisA000108`, ported from FormalConjectures
`OEIS/108.lean` and checked against oeis.org/A000108. Fractional parts of
sums of Catalan-number reciprocals; `catalan` and `Int.fract` are
Mathlib's (`catalan n = Nat.centralBinom n / (n + 1)` by
`catalan_eq_centralBinom_div`). -/

/-- Reciprocals of Catalan numbers. -/
def aRat (n : ℕ) : ℚ := (catalan n : ℚ)⁻¹

/-- Sums of Catalan-number reciprocals. -/
def catalanReciprocalSum (j k : ℕ) : ℚ :=
  (Finset.Icc j k).sum aRat

/-- The index condition on `(j, k)`. -/
def IndexCond (j k : ℕ) : Prop :=
  1 ≤ k ∧ min 2 k ≤ j ∧ j ≤ k

/-- The fractional part of a rational number. -/
def fracPart (q : ℚ) : ℚ := Int.fract q

/-- Distinct index pairs give distinct fractional parts. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def catalanReciprocalSum_fracPart_inj : Prop :=
  ∀ ⦃j₁ k₁ j₂ k₂ : ℕ⦄,
    IndexCond j₁ k₁ → IndexCond j₂ k₂ →
    (j₁, k₁) ≠ (j₂, k₂) →
    fracPart (catalanReciprocalSum j₁ k₁) ≠
      fracPart (catalanReciprocalSum j₂ k₂)

private theorem reciprocal_pos (n : ℕ) : 0 < aRat n := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hp := Nat.centralBinom_pos n
  have hc : 0 < catalan n := by nlinarith
  exact inv_pos.mpr (by exact_mod_cast hc)

private theorem reciprocal_decay (n : ℕ) (hn : 2 ≤ n) :
    aRat (n + 1) ≤ (2 / 5 : ℚ) * aRat n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n + 1),
    ← succ_mul_catalan_eq_centralBinom n] at h
  have he : (n + 1) * ((n + 2) * catalan (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    convert h using 1; ring
  have he := mul_left_cancel₀ (by omega : n + 1 ≠ 0) he
  have heq : ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by exact_mod_cast he
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (catalan n : ℚ) := inv_pos.mp (reciprocal_pos n)
  have hc' : 0 < (catalan (n + 1) : ℚ) := inv_pos.mp (reciprocal_pos (n + 1))
  have hg : (5 : ℚ) * catalan n ≤ 2 * catalan (n + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnq) (le_of_lt hc)]
  have hi := (inv_le_inv₀ hc' (mul_pos (by norm_num : (0 : ℚ) < 5 / 2) hc)).mpr
    (by linarith : (5 / 2 : ℚ) * catalan n ≤ catalan (n + 1))
  simpa [aRat, mul_inv_rev, mul_comm] using hi

private theorem reciprocal_antitone (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) :
    aRat m ≤ aRat n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    have hd := reciprocal_decay m (by omega)
    have hp := reciprocal_pos m
    linarith

private theorem sum_leading (j k : ℕ) (hjk : j ≤ k) :
    aRat j ≤ catalanReciprocalSum j k := by
  exact Finset.single_le_sum (fun i _ => le_of_lt (reciprocal_pos i))
    (Finset.mem_Icc.mpr ⟨le_rfl, hjk⟩)

private theorem sum_bound (j k : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    catalanReciprocalSum j k ≤ (5 / 3 : ℚ) * aRat j := by
  have hb : catalanReciprocalSum j k + (2 / 3 : ℚ) * aRat k ≤
      (5 / 3 : ℚ) * aRat j := by
    induction k, hjk using Nat.le_induction with
    | base => simp [catalanReciprocalSum]; linarith
    | succ k hjk ih =>
      have hd := reciprocal_decay k (by omega)
      rw [catalanReciprocalSum, Finset.sum_Icc_succ_top (by omega)]
      change catalanReciprocalSum j k + aRat (k + 1) +
        (2 / 3 : ℚ) * aRat (k + 1) ≤ (5 / 3 : ℚ) * aRat j
      linarith
  have hp := reciprocal_pos k
  linarith

private theorem sum_separation (j₁ k₁ j₂ k₂ : ℕ) (hj₁ : 2 ≤ j₁)
    (h₁ : j₁ ≤ k₁) (h₂ : j₂ ≤ k₂) (hj : j₁ < j₂) :
    catalanReciprocalSum j₂ k₂ < catalanReciprocalSum j₁ k₁ := by
  have hb := sum_bound j₂ k₂ (by omega) h₂
  have ha := reciprocal_antitone (j₁ + 1) j₂ (by omega) (by omega)
  have hd := reciprocal_decay j₁ hj₁
  have hp := reciprocal_pos j₁
  have hl := sum_leading j₁ k₁ h₁
  linarith

private theorem sum_strict_endpoint (j k₁ k₂ : ℕ) (h₁ : j ≤ k₁) (hk : k₁ < k₂) :
    catalanReciprocalSum j k₁ < catalanReciprocalSum j k₂ := by
  exact Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc le_rfl (le_of_lt hk))
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    (by simp only [Finset.mem_Icc]; omega) (reciprocal_pos k₂)
    (fun i _ _ => le_of_lt (reciprocal_pos i))

private theorem ordinary_fract (j k : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    fracPart (catalanReciprocalSum j k) = catalanReciprocalSum j k ∧
      0 < catalanReciprocalSum j k := by
  have hp := lt_of_lt_of_le (reciprocal_pos j) (sum_leading j k hjk)
  have hb := sum_bound j k hj hjk
  have ha := reciprocal_antitone 2 j le_rfl hj
  have htwo : aRat 2 = 1 / 2 := by norm_num [aRat, catalan_two]
  have hu : catalanReciprocalSum j k < 1 := by linarith
  exact ⟨Int.fract_eq_self.mpr ⟨le_of_lt hp, hu⟩, hp⟩

private theorem ordinary_injective (j₁ k₁ j₂ k₂ : ℕ) (hj₁ : 2 ≤ j₁) (hj₂ : 2 ≤ j₂)
    (h₁ : j₁ ≤ k₁) (h₂ : j₂ ≤ k₂)
    (he : catalanReciprocalSum j₁ k₁ = catalanReciprocalSum j₂ k₂) :
    (j₁, k₁) = (j₂, k₂) := by
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · have hs := sum_separation j₁ k₁ j₂ k₂ hj₁ h₁ h₂ h
      linarith
    · exact h
    · have hs := sum_separation j₂ k₂ j₁ k₁ hj₂ h₂ h₁ h
      linarith
  subst j₂
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with h | h | h
    · have hs := sum_strict_endpoint j₁ k₁ k₂ h₁ h
      linarith
    · exact h
    · have hs := sum_strict_endpoint j₁ k₂ k₁ h₂ h
      linarith
  subst k₂
  rfl

/--
Resolved true: The OEIS conjecture (Z.-W. Sun, 2015): 'All the rational numbers Sum_{i=j..k}
1/a(i) with 0 < min{2,k} <= j <= k have pairwise distinct fractional parts'. It matches
IndexCond (1 <= k, min 2 k <= j <= k). formal-conjectures tags it research solved, with a public
formal proof found by the arXiv:2605.22763 methods. A short elementary proof also checks out:
C_{i+1}/C_i >= 5/2 for i >= 2, so the tail after j sums to at most (2/3)/C_j. Hence every sum
with j >= 2 is < 1 and equals its fractional part, sums are injective in (j,k), and (1,1) gives
fractional part 0 while every other sum is positive. The OEIS page still says 'Conjecture'. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: OEIS A000108, comment by Zhi-Wei Sun (24 Sep 2015), https://oeis.org/A000108;
formal-conjectures OEIS/108.lean, catalanReciprocalSum_fracPart_inj,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/108.lean;
public WIP formal proof (fork),
https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/108.wip.lean#L255;
G. Tsoukalas et al., Advancing Mathematics Research with AI-Driven Formal Proof Search,
arXiv:2605.22763v2, https://arxiv.org/abs/2605.22763. Moved from
`OpenConjectures/NumberTheory/OeisA000108`.
-/
public theorem catalanReciprocalSum_fracPart_inj_holds : catalanReciprocalSum_fracPart_inj := by
  intro j₁ k₁ j₂ k₂ h₁ h₂ hne he
  obtain ⟨hk₁, hj₁, hjk₁⟩ := h₁
  obtain ⟨hk₂, hj₂, hjk₂⟩ := h₂
  have hex : fracPart (catalanReciprocalSum 1 1) = 0 := by
    simp [fracPart, catalanReciprocalSum, aRat]
  by_cases hke₁ : k₁ = 1
  · subst k₁
    have hje₁ : j₁ = 1 := by omega
    subst j₁
    by_cases hke₂ : k₂ = 1
    · subst k₂
      have hje₂ : j₂ = 1 := by omega
      subst j₂
      exact hne rfl
    · have hj₂' : 2 ≤ j₂ := by omega
      obtain ⟨hf, hp⟩ := ordinary_fract j₂ k₂ hj₂' hjk₂
      rw [hex, hf] at he
      linarith
  · have hj₁' : 2 ≤ j₁ := by omega
    obtain ⟨hf₁, hp₁⟩ := ordinary_fract j₁ k₁ hj₁' hjk₁
    by_cases hke₂ : k₂ = 1
    · subst k₂
      have hje₂ : j₂ = 1 := by omega
      subst j₂
      rw [hf₁, hex] at he
      linarith
    · have hj₂' : 2 ≤ j₂ := by omega
      obtain ⟨hf₂, _⟩ := ordinary_fract j₂ k₂ hj₂' hjk₂
      rw [hf₁, hf₂] at he
      exact hne (ordinary_injective j₁ k₁ j₂ k₂ hj₁' hj₂' hjk₁ hjk₂ he)

end MathlibExt.NumberTheory.OeisA000108Wanted
