/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bogolyubov's lemma for finite abelian groups

The large spectrum of a nonempty set of density `δ` contains at most `δ⁻²` characters at a
suitable threshold. If all those characters have nonnegative real part at a point, the point
belongs to `2A - 2A`. This is the Fourier argument in Green and Tao, *An inverse theorem for the
Gowers `U³(G)` norm*, arXiv:math/0503014, Lemma 6.3.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace MathlibExt.Combinatorics.Additive

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
private theorem norm_char_sum_sq [Finite G] (A : Finset G) (χ : AddChar G ℂ) :
    ((‖∑ b ∈ A, χ b‖ ^ 2 : ℝ) : ℂ) = ∑ b ∈ A, ∑ c ∈ A, χ (b - c) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

private theorem sum_norm_char_sum_sq (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖∑ b ∈ A, χ b‖ ^ 2 = Fintype.card G * A.card := by
  classical
  have h : ((∑ χ : AddChar G ℂ, ‖∑ b ∈ A, χ b‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card G * A.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_char_sum_sq]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm) ?_
    simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
    simp [mul_comm]
  exact Complex.ofReal_injective h

omit [Fintype G] in
private theorem sum_norm_char_sum_fourth_eq_zero [Finite G] (A : Finset G) (x : G)
    (hx : ∀ b₁ ∈ A, ∀ b₂ ∈ A, ∀ b₃ ∈ A, ∀ b₄ ∈ A, x ≠ b₁ + b₂ - b₃ - b₄) :
    ∑ χ : AddChar G ℂ, ((‖∑ b ∈ A, χ b‖ ^ 2 : ℝ) : ℂ) ^ 2 * χ x = 0 := by
  classical
  let := Fintype.ofFinite G
  simp_rw [norm_char_sum_sq, sq, Finset.sum_mul_sum, Finset.sum_mul, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b₁ hb₁ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b₂ hb₂ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b₃ hb₃ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b₄ hb₄ => ?_
  have hne : b₁ - b₃ + (b₂ - b₄) + x ≠ 0 := fun h =>
    hx _ hb₃ _ hb₄ _ hb₁ _ hb₂ (calc
      x = (b₁ - b₃ + (b₂ - b₄) + x) - (b₁ - b₃ + (b₂ - b₄)) := by abel
      _ = _ := by rw [h]; abel)
  rw [AddChar.sum_apply_eq_ite, ite_eq_right hne]

private theorem large_spectrum_card {ι : Type*} [Fintype ι] (a : ι → ℝ) {n β : ℝ}
    (hβ : 0 < β) (hn : 0 ≤ n) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = n * β)
    (s : Finset ι) (hs : ∀ i ∈ s, β ^ 3 ≤ n * a i) : (s.card : ℝ) * β ^ 2 ≤ n ^ 2 := by
  have h : (s.card : ℝ) * β ^ 2 * β ≤ n ^ 2 * β := by
    calc
      _ = ∑ i ∈ s, β ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ s, n * a i := Finset.sum_le_sum hs
      _ = n * ∑ i ∈ s, a i := (Finset.mul_sum _ _ _).symm
      _ ≤ n * ∑ i, a i := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => ha i) hn
      _ = n ^ 2 * β := by rw [hsum]; ring
  exact le_of_mul_le_mul_right h hβ

private theorem real_fourth_moment_pos {ι : Type*} [Fintype ι] (a c : ι → ℝ) (i₀ : ι)
    {n β : ℝ} (hβ : 0 < β) (hn : 0 < n) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = n * β)
    (ha₀ : a i₀ = β ^ 2) (hc₀ : c i₀ = 1) (hc : ∀ i, -1 ≤ c i)
    (hcΓ : ∀ i, β ^ 3 ≤ n * a i → 0 ≤ c i) : 0 < ∑ i, a i ^ 2 * c i := by
  classical
  -- Away from the trivial character a summand is at least `-(β³ / n) * a i`.
  have hterm : ∀ i ∈ univ.erase i₀, -(β ^ 3 * a i) ≤ n * (a i ^ 2 * c i) := by
    intro i _
    have hai := ha i
    by_cases h : β ^ 3 ≤ n * a i
    · have hci := hcΓ i h
      have : 0 ≤ n * (a i ^ 2 * c i) := by positivity
      nlinarith [pow_pos hβ 3]
    · replace h := not_le.mp h
      have hci := hc i
      nlinarith [mul_nonneg (mul_nonneg hn.le (sq_nonneg (a i))) (by linarith : 0 ≤ c i + 1),
        mul_nonneg hai (by linarith : 0 ≤ β ^ 3 - n * a i)]
  have h₁ := Finset.sum_le_sum hterm
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h₁
  have h₂ := Finset.add_sum_erase univ a (mem_univ i₀)
  have h₃ := Finset.add_sum_erase univ (fun i => a i ^ 2 * c i) (mem_univ i₀)
  rw [hsum, ha₀] at h₂
  rw [← h₃, ha₀, hc₀]
  have hS : ∑ i ∈ univ.erase i₀, a i = n * β - β ^ 2 := by linarith
  rw [hS] at h₁
  have : 0 < n * ((β ^ 2) ^ 2 * 1 + ∑ i ∈ univ.erase i₀, a i ^ 2 * c i) := by
    nlinarith [pow_pos hβ 5]
  exact pos_of_mul_pos_right this hn.le

/-- **Bogolyubov's lemma.** For a nonempty finite set `A` in a finite abelian group `G`, there
is a set of at most `(|G| / |A|)²` characters such that any point at which those characters
have nonnegative real part lies in `2A - 2A`. See Lemma 6.3 of Green and Tao,
arXiv:math/0503014 (the Bohr neighborhood of radius `1/4` has this real-part condition). -/
public theorem exists_characters_for_two_sub_two (A : Finset G) (hA : A.Nonempty) :
    ∃ S : Finset (AddChar G ℂ), (S.card : ℝ) * (A.card : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 ∧
      ∀ x : G, (∀ χ ∈ S, 0 ≤ (χ x).re) →
        ∃ b₁ ∈ A, ∃ b₂ ∈ A, ∃ b₃ ∈ A, ∃ b₄ ∈ A, x = b₁ + b₂ - b₃ - b₄ := by
  classical
  have hβ : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hn : (0 : ℝ) < Fintype.card G := by positivity
  let a (χ : AddChar G ℂ) : ℝ := ‖∑ b ∈ A, χ b‖ ^ 2
  let S := univ.filter fun χ => (A.card : ℝ) ^ 3 ≤ Fintype.card G * a χ
  refine ⟨S, large_spectrum_card a hβ hn.le (fun _ => sq_nonneg _) (sum_norm_char_sum_sq A)
    S fun _ h => (mem_filter.mp h).2, ?_⟩
  intro x hx
  by_contra! hnot
  have hz := congrArg Complex.re (sum_norm_char_sum_fourth_eq_zero A x hnot)
  rw [Complex.re_sum, Complex.zero_re] at hz
  simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul] at hz
  refine (real_fourth_moment_pos a (fun χ => (χ x).re) 0 hβ hn
    (fun _ => sq_nonneg _) (sum_norm_char_sum_sq A) ?_ ?_ ?_ ?_).ne' hz
  · simp [a]
  · simp
  · intro χ
    simpa only [AddChar.norm_apply] using (abs_le.mp (Complex.abs_re_le_norm (χ x))).1
  · exact fun χ h => hx χ (mem_filter.mpr ⟨mem_univ _, h⟩)

end MathlibExt.Combinatorics.Additive
