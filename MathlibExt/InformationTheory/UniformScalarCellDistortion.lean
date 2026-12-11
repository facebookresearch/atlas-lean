/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Squared distortion of interval quantizers for a uniform scalar source -/

namespace InformationTheory

open scoped BigOperators

private theorem cell_integral (a b c : ℝ) :
    (∫ x in a..b, (x - c) ^ 2) =
      (b - a) ^ 3 / 12 + (b - a) * (c - (a + b) / 2) ^ 2 := by
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => (y - c) ^ 3 / 3) ((x - c) ^ 2) x := by
    have hp : HasDerivAt (fun y : ℝ => (y - c) ^ 3) (3 * (x - c) ^ 2) x := by
      have h := (hasDerivAt_pow 3 (x - c)).comp x ((hasDerivAt_id' x).sub_const c)
      simpa [Function.comp_def] using h
    convert hp.div_const 3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x : ℝ => (x - c) ^ 2).intervalIntegrable _ _)]
  ring

private theorem sum_widths (t : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (t (i + 1) - t i)) = t n - t 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem cell_defect_zero {w h s : ℝ} (hw : 0 ≤ w) (hh : 0 < h) :
    w * s ^ 2 + (w - h) ^ 2 * (w + 2 * h) / 12 = 0 ↔ w = h ∧ s = 0 := by
  constructor
  · intro he
    have hfirst : 0 ≤ w * s ^ 2 := mul_nonneg hw (sq_nonneg s)
    have hwidth : w = h := by
      by_contra hne
      have hsq : 0 < (w - h) ^ 2 := by
        have hn : w - h ≠ 0 := sub_ne_zero.mpr hne
        positivity
      have hpos : 0 < (w - h) ^ 2 * (w + 2 * h) / 12 :=
        div_pos (mul_pos hsq (by linarith)) (by norm_num)
      linarith
    refine ⟨hwidth, ?_⟩
    subst w
    have hz : h * s ^ 2 = 0 := by simpa using he
    by_contra hs
    have hsq : 0 < s ^ 2 := by positivity
    exact (mul_pos hh hsq).ne' hz
  · rintro ⟨rfl, rfl⟩
    simp

/-- **Uniform scalar quantization has a sharp finite-cell distortion bound.**
Let an interval of positive length `A` be partitioned by `N` consecutive cells. Write `w i`
and `mid i` for the width and midpoint of cell `i`, `z i` for its reconstruction, and `h = A/N`.
Under the uniform source law, squared distortion is `h²/12` plus two nonnegative corrections:
one for displacement from each midpoint and one for unequal cell widths. The lower bound is
attained exactly when every cell has width `h` and uses its midpoint. Repeated cuts are allowed;
a zero-width cell cannot occur at equality.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.1, pp. 477–478, (24.1)–(24.3), decomposes the squared error by
intervals and uses a high-rate approximation for a general density. The finite uniform-law
identity, including the equality criterion, is proved here without that approximation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_scalar_cell_distortion {N : ℕ} (t z : ℕ → ℝ) (hN : 0 < N)
    (ht : ∀ i < N, t i ≤ t (i + 1)) (hspan : t 0 < t N) :
    let A := t N - t 0
    let w := fun i : ℕ => t (i + 1) - t i
    let mid := fun i : ℕ => (t i + t (i + 1)) / 2
    let h := A / (N : ℝ)
    let E := (∑ i ∈ Finset.range N, (∫ x in t i..t (i + 1), (x - z i) ^ 2)) / A
    let G := fun i : ℕ =>
      w i * (z i - mid i) ^ 2 + (w i - h) ^ 2 * (w i + 2 * h) / 12
    E = h ^ 2 / 12 + (∑ i ∈ Finset.range N, G i) / A ∧
      h ^ 2 / 12 ≤ E ∧
      (E = h ^ 2 / 12 ↔ ∀ i < N, w i = h ∧ z i = mid i) := by
  intro A w mid h E G
  have hA : 0 < A := sub_pos.mpr hspan
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos hA hn
  have hNh : (N : ℝ) * h = A := by
    dsimp only [h]
    field_simp [hn.ne']
  have hw (i : ℕ) (hi : i < N) : 0 ≤ w i := sub_nonneg.mpr (ht i hi)
  have htotal : ∑ i ∈ Finset.range N, w i = A := sum_widths t N
  have hsum :
      (∑ i ∈ Finset.range N, (∫ x in t i..t (i + 1), (x - z i) ^ 2)) =
        A * (h ^ 2 / 4) - (N : ℝ) * (h ^ 3 / 6) + ∑ i ∈ Finset.range N, G i := by
    calc
      _ = ∑ i ∈ Finset.range N, (w i * (h ^ 2 / 4) - h ^ 3 / 6 + G i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [cell_integral]
        dsimp only [G, w, mid]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfactor : (N : ℝ) * (h ^ 3 / 6) = A * (h ^ 2 / 6) := by
    rw [← hNh]
    ring
  have hid : E = h ^ 2 / 12 + (∑ i ∈ Finset.range N, G i) / A := by
    dsimp only [E]
    rw [hsum, hfactor]
    field_simp [hA.ne']; ring
  have hG (i : ℕ) (hi : i ∈ Finset.range N) : 0 ≤ G i := by
    have hwi := hw i (Finset.mem_range.mp hi)
    exact add_nonneg (mul_nonneg hwi (sq_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith : 0 ≤ w i + 2 * h)) (by norm_num))
  have hnon : 0 ≤ ∑ i ∈ Finset.range N, G i := Finset.sum_nonneg hG
  refine ⟨hid, ?_, ?_⟩
  · linarith [div_nonneg hnon hA.le]
  · constructor
    · intro he i hi
      have hz : (∑ j ∈ Finset.range N, G j) / A = 0 := by linarith [hid]
      have hz' : (∑ j ∈ Finset.range N, G j) = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right hA.ne'
      have hGi := (Finset.sum_eq_zero_iff_of_nonneg hG).mp hz' i (Finset.mem_range.mpr hi)
      obtain ⟨hwi, hzi⟩ :=
        (cell_defect_zero (s := z i - mid i) (hw i hi) hh).mp hGi
      exact ⟨hwi, sub_eq_zero.mp hzi⟩
    · intro hall
      have hz : (∑ i ∈ Finset.range N, G i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨hwi, hzi⟩ := hall i (Finset.mem_range.mp hi)
        simp [G, hwi, hzi]
      simpa [hz] using hid

end InformationTheory
