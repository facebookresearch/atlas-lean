/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.FalconerDistanceSet
import Mathlib.Analysis.Real.OfDigits

/-!
# Falconer's compact sets with null distance sets

Take binary expansions in each coordinate with the same prescribed zero blocks. At the end
of such a block the set lies close to a dyadic lattice. Squared distances on the lattice are
integer multiples of the same scale, so there are many fewer distances than pairs of points.
Deleting the prescribed zeros gives a Hölder map onto the unit cube, providing the matching
lower dimension bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace FalconerDistanceSetWanted

private abbrev Digits := ℕ → Fin 2

/-- The integer represented by the first `n` binary digits, read from left to right. -/
private def binaryPrefix (a : Digits) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * binaryPrefix a n + (a n).val

private theorem prefix_lt (a : Digits) (n : ℕ) : binaryPrefix a n < 2 ^ n := by
  induction n with
  | zero => simp [binaryPrefix]
  | succ n ih =>
    have h := (a n).isLt
    rw [binaryPrefix, pow_succ]
    omega

private noncomputable def scale (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_eq_inv (n : ℕ) : scale n = ((2 : ℝ) ^ n)⁻¹ := by
  simp [scale, inv_pow, one_div]

private theorem scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem prefix_sum (a : Digits) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i = (binaryPrefix a n : ℝ) * scale n := by
  induction n with
  | zero => simp [binaryPrefix]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, binaryPrefix]
    simp only [Real.ofDigitsTerm, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, ← scale_eq_inv]
    rw [show scale (n + 1) = scale n * (1 / 2) by simp [scale, pow_succ]]
    ring

private theorem digits_split (a : Digits) (n : ℕ) :
    Real.ofDigits a = scale n * ((binaryPrefix a n : ℝ) + Real.ofDigits (fun i ↦ a (i + n))) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a n, prefix_sum, scale_eq_inv n]
  ring

private theorem prefix_residual (a : Digits) (n : ℕ) :
    |Real.ofDigits a - scale n * (binaryPrefix a n : ℝ)| ≤ scale n := by
  rw [digits_split a n, mul_add, add_sub_cancel_left, abs_mul,
    abs_of_pos (scale_pos n), abs_of_nonneg (Real.ofDigits_nonneg _)]
  exact mul_le_of_le_one_right (scale_pos n).le (Real.ofDigits_le_one _)

/-- If the digits from `n` to `m` are zero, truncating at `n` already agrees with
truncating at `m`. -/
private theorem prefix_freeze (a : Digits) {n m : ℕ} (hnm : n ≤ m)
    (ha : ∀ i, n ≤ i → i < m → a i = 0) :
    |Real.ofDigits a - scale n * (binaryPrefix a n : ℝ)| ≤ scale m := by
  have he : ∑ i ∈ Finset.range m, Real.ofDigitsTerm a i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i := by
    symm
    refine Finset.sum_subset (Finset.range_mono hnm) ?_
    intro i hi hni
    rw [Real.ofDigitsTerm, ha i (by simpa using hni) (Finset.mem_range.mp hi)]
    simp
  rw [prefix_sum, prefix_sum] at he
  rw [mul_comm (scale n) (binaryPrefix a n : ℝ), ← he,
    mul_comm (binaryPrefix a m : ℝ) (scale m)]
  exact prefix_residual a m

/-- The number of free digits before position `n`. A true mask entry leaves a digit free. -/
private def rank (mask : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rank mask n + if mask n then 1 else 0

private def insertZeros (mask : ℕ → Bool) (a : Digits) (n : ℕ) : Fin 2 :=
  if mask n then a (rank mask n) else 0

private noncomputable def encode (mask : ℕ → Bool) (a : Digits) : ℝ :=
  Real.ofDigits (insertZeros mask a)

private theorem continuous_encode (mask : ℕ → Bool) : Continuous (encode mask) := by
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro n
  cases h : mask n
  · simpa [insertZeros, h] using (continuous_const : Continuous (fun _ : Digits ↦ (0 : Fin 2)))
  · simpa [insertZeros, h] using (continuous_apply (rank mask n) :
      Continuous (fun a : Digits ↦ a (rank mask n)))

/-- Inserting common zeros cannot shrink the gap between two ordered integer prefixes.
The integrality of the previous gap matters when a new free digit is appended. -/
private theorem prefix_gap (mask : ℕ → Bool) (a b : Digits) (n : ℕ)
    (h : binaryPrefix b (rank mask n) ≤ binaryPrefix a (rank mask n)) :
    (binaryPrefix a (rank mask n) : ℤ) - binaryPrefix b (rank mask n) ≤
      (binaryPrefix (insertZeros mask a) n : ℤ) - binaryPrefix (insertZeros mask b) n := by
  induction n with
  | zero => simp [rank, binaryPrefix]
  | succ n ih =>
    cases hm : mask n with
    | false =>
      simp only [rank, hm, Bool.false_eq_true, ite_false, add_zero] at h ⊢
      have hh := ih h
      have hh₀ : (binaryPrefix b (rank mask n) : ℤ) ≤ binaryPrefix a (rank mask n) := by
        exact_mod_cast h
      simp [binaryPrefix, insertZeros, hm]
      omega
    | true =>
      simp only [rank, hm, ite_true] at h ⊢
      simp only [binaryPrefix] at h
      have h₁ := (a (rank mask n)).isLt
      have h₂ := (b (rank mask n)).isLt
      have hp : binaryPrefix b (rank mask n) ≤ binaryPrefix a (rank mask n) := by omega
      have hh := ih hp
      simp [binaryPrefix, insertZeros, hm]
      omega

private theorem prefix_abs_gap (mask : ℕ → Bool) (a b : Digits) (n : ℕ) :
    |(binaryPrefix a (rank mask n) : ℝ) - binaryPrefix b (rank mask n)| ≤
      |(binaryPrefix (insertZeros mask a) n : ℝ) - binaryPrefix (insertZeros mask b) n| := by
  have aux (u v : Digits) (h : binaryPrefix v (rank mask n) ≤ binaryPrefix u (rank mask n)) :
      |(binaryPrefix u (rank mask n) : ℝ) - binaryPrefix v (rank mask n)| ≤
        |(binaryPrefix (insertZeros mask u) n : ℝ) - binaryPrefix (insertZeros mask v) n| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    refine le_trans ?_ (le_abs_self _)
    exact_mod_cast prefix_gap mask u v n h
  rcases le_total (binaryPrefix b (rank mask n)) (binaryPrefix a (rank mask n)) with h | h
  · exact aux a b h
  · rw [abs_sub_comm (binaryPrefix a (rank mask n) : ℝ),
      abs_sub_comm (binaryPrefix (insertZeros mask a) n : ℝ)]
    exact aux b a h

private theorem digits_gap (a b : Digits) (n : ℕ) :
    |Real.ofDigits a - Real.ofDigits b -
      scale n * ((binaryPrefix a n : ℝ) - binaryPrefix b n)| ≤ scale n := by
  rw [digits_split a n, digits_split b n]
  rw [show scale n * ((binaryPrefix a n : ℝ) + Real.ofDigits (fun i ↦ a (i + n))) -
      scale n * ((binaryPrefix b n : ℝ) + Real.ofDigits (fun i ↦ b (i + n))) -
      scale n * ((binaryPrefix a n : ℝ) - binaryPrefix b n) =
      scale n * (Real.ofDigits (fun i ↦ a (i + n)) - Real.ofDigits (fun i ↦ b (i + n))) by ring,
    abs_mul, abs_of_pos (scale_pos n)]
  apply mul_le_of_le_one_right (scale_pos n).le
  simpa only [sub_zero] using (abs_sub_le_of_le_of_le
    (Real.ofDigits_nonneg (fun i ↦ a (i + n))) (Real.ofDigits_le_one _)
    (Real.ofDigits_nonneg (fun i ↦ b (i + n))) (Real.ofDigits_le_one _))

private theorem decode_at_scale (mask : ℕ → Bool) (a b : Digits) (n : ℕ)
    (h : |encode mask a - encode mask b| ≤ scale n) :
    |Real.ofDigits a - Real.ofDigits b| ≤ 3 * scale (rank mask n) := by
  have hd := digits_gap a b (rank mask n)
  have he := digits_gap (insertZeros mask a) (insertZeros mask b) n
  have hp :
      |(binaryPrefix (insertZeros mask a) n : ℝ) - binaryPrefix (insertZeros mask b) n| ≤ 2 := by
    let X := Real.ofDigits (insertZeros mask a) - Real.ofDigits (insertZeros mask b)
    let Y := scale n *
      ((binaryPrefix (insertZeros mask a) n : ℝ) - binaryPrefix (insertZeros mask b) n)
    have ht := abs_add_le X (Y - X)
    rw [show X + (Y - X) = Y by ring, abs_sub_comm Y X] at ht
    have hh : |Y| ≤ 2 * scale n := by
      have he' : |X - Y| ≤ scale n := he
      have h' : |X| ≤ scale n := h
      linarith
    rw [show |Y| = scale n * |(binaryPrefix (insertZeros mask a) n : ℝ) -
        binaryPrefix (insertZeros mask b) n| by simp [Y, abs_mul, abs_of_pos (scale_pos n)]] at hh
    exact (mul_le_mul_iff_right₀ (scale_pos n)).mp (by simpa only [mul_comm] using hh)
  have hpp := (prefix_abs_gap mask a b n).trans hp
  have hmul := mul_le_mul_of_nonneg_left hpp (scale_pos (rank mask n)).le
  rw [← abs_of_pos (scale_pos (rank mask n)), ← abs_mul,
    abs_of_pos (scale_pos (rank mask n))] at hmul
  have ht := abs_add_le (Real.ofDigits a - Real.ofDigits b -
      scale (rank mask n) * ((binaryPrefix a (rank mask n) : ℝ) - binaryPrefix b (rank mask n)))
    (scale (rank mask n) * ((binaryPrefix a (rank mask n) : ℝ) - binaryPrefix b (rank mask n)))
  rw [sub_add_cancel] at ht
  linarith

/-- At stage `j` start at position `a`. The new free block ends at `cut j a`,
so the earlier positions and the extra zeros at the end have negligible relative size. -/
private def cut (j a : ℕ) : ℕ := (j + 2) ^ 2 * (a + 1)

private noncomputable def boundary (c : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ⌈c * (cut j (boundary c j) : ℝ)⌉₊ + (j + 1)

private noncomputable def cutAt (c : ℝ) (j : ℕ) : ℕ := cut j (boundary c j)

private theorem boundary_lt_cut (c : ℝ) (j : ℕ) : boundary c j < cutAt c j := by
  unfold cutAt cut
  have h : 1 ≤ (j + 2) ^ 2 := one_le_pow₀ (by omega)
  have hh := Nat.mul_le_mul_right (boundary c j + 1) h
  rw [one_mul] at hh
  exact (Nat.lt_succ_self _).trans_le hh

private theorem boundary_lower (c : ℝ) (j : ℕ) :
    c * (cutAt c j : ℝ) ≤ boundary c (j + 1) := by
  rw [boundary, Nat.cast_add]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))

private theorem boundary_extra {c : ℝ} (hc : 2 ≤ c) (j : ℕ) :
    2 * cutAt c j + (j + 1) ≤ boundary c (j + 1) := by
  rw [boundary]
  apply Nat.add_le_add_right
  have h := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (cutAt c j))).trans
    (Nat.le_ceil (c * (cutAt c j : ℝ)))
  exact_mod_cast h

private theorem cut_lt_boundary {c : ℝ} (hc : 2 ≤ c) (j : ℕ) :
    cutAt c j < boundary c (j + 1) := by
  have h := boundary_extra hc j
  omega

private theorem boundary_strictMono {c : ℝ} (hc : 2 ≤ c) : StrictMono (boundary c) :=
  strictMono_nat_of_lt_succ fun j ↦ (boundary_lt_cut c j).trans (cut_lt_boundary hc j)

private theorem boundary_ge {c : ℝ} (hc : 2 ≤ c) (j : ℕ) : j ≤ boundary c j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hj := boundary_strictMono hc (Nat.lt_succ_self j)
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt hj)

private noncomputable def active (c : ℝ) (n : ℕ) : Bool := by
  classical
  exact decide (∃ j, boundary c j ≤ n ∧ n < cutAt c j)

private theorem active_free {c : ℝ} {j i : ℕ} (hi₀ : boundary c j ≤ i)
    (hi₁ : i < cutAt c j) : active c i = true := by
  classical
  simpa only [active, decide_eq_true_eq] using (show ∃ k, _ from ⟨j, hi₀, hi₁⟩)

private theorem active_frozen {c : ℝ} (hc : 2 ≤ c) {j i : ℕ} (hi₀ : cutAt c j ≤ i)
    (hi₁ : i < boundary c (j + 1)) : active c i = false := by
  classical
  simp only [active, decide_eq_false_iff_not]
  rintro ⟨k, hk₀, hk₁⟩
  rcases lt_trichotomy k j with h | rfl | h
  · exact (not_lt_of_ge ((boundary_strictMono hc).monotone (Nat.succ_le_of_lt h)))
      ((boundary_lt_cut c j).trans_le (hi₀.trans (hk₁.trans (cut_lt_boundary hc k)).le))
  · exact (not_lt_of_ge hi₀) hk₁
  · have hh := (boundary_strictMono hc).monotone (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hh.trans hk₀)) hi₁

private theorem rank_add_const (mask : ℕ → Bool) (b : Bool) (a k : ℕ)
    (h : ∀ i, a ≤ i → i < a + k → mask i = b) :
    rank mask (a + k) = rank mask a + if b then k else 0 := by
  induction k with
  | zero => cases b <;> simp
  | succ k ih =>
    rw [Nat.add_succ, rank, h (a + k) (by omega) (by omega), ih (fun i hi hi' ↦ h i hi (by omega))]
    cases b <;> simp [Nat.add_assoc]

private theorem rank_on_free {c : ℝ} {j n : ℕ} (h₀ : boundary c j ≤ n)
    (h₁ : n ≤ cutAt c j) :
    rank (active c) n = rank (active c) (boundary c j) + (n - boundary c j) := by
  have h := rank_add_const (active c) true (boundary c j) (n - boundary c j)
    (fun i hi hi' ↦ active_free hi (by omega))
  simpa only [Nat.add_sub_of_le h₀, ite_true] using h

private theorem rank_on_frozen {c : ℝ} (hc : 2 ≤ c) {j n : ℕ} (h₀ : cutAt c j ≤ n)
    (h₁ : n ≤ boundary c (j + 1)) : rank (active c) n = rank (active c) (cutAt c j) := by
  have h := rank_add_const (active c) false (cutAt c j) (n - cutAt c j)
    (fun i hi hi' ↦ active_frozen hc hi (by omega))
  simpa only [Nat.add_sub_of_le h₀, Bool.false_eq_true, ite_false, add_zero] using h

private theorem stage_exists {c : ℝ} (hc : 2 ≤ c) (n : ℕ) :
    ∃ j, boundary c j ≤ n ∧ n < boundary c (j + 1) := by
  have ex : ∃ j, n < boundary c (j + 1) :=
    ⟨n, (Nat.lt_succ_self _).trans_le (boundary_ge hc _)⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  generalize he : Nat.find ex = j
  cases j with
  | zero => simp [boundary]
  | succ j => exact le_of_not_gt (Nat.find_min ex (by omega : j < Nat.find ex))

private theorem endpoint_density {c r : ℝ} (hc : 2 ≤ c) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hrc : r * c < 1) :
    ∀ᶠ j in atTop, r * (boundary c (j + 1) : ℝ) ≤ rank (active c) (boundary c (j + 1)) := by
  have hε : 0 < 1 - r * c := sub_pos.mpr hrc
  obtain ⟨J, hJ⟩ := exists_nat_ge (1 - r * c)⁻¹
  filter_upwards [eventually_ge_atTop J] with j hj
  let a := boundary c j
  let n := cutAt c j
  have hja : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ 2 := by
    nlinarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
  have hcut : ((j : ℝ) + 2) * ((a : ℝ) + j + 2) ≤ n := by
    calc
      _ = ((j : ℝ) + 2) * a + ((j : ℝ) + 2) ^ 2 := by ring
      _ ≤ ((j : ℝ) + 2) ^ 2 * a + ((j : ℝ) + 2) ^ 2 := by gcongr
      _ = _ := by simp [n, cutAt, cut, a]; ring
  have hlarge : 1 ≤ (1 - r * c) * ((j : ℝ) + 2) := by
    rw [mul_comm]
    apply (inv_le_iff_one_le_mul₀ hε).mp
    exact hJ.trans (by exact_mod_cast (show J ≤ j + 2 by omega))
  have hcost : (a : ℝ) + j + 2 ≤ (1 - r * c) * n := by
    calc
      _ = 1 * ((a : ℝ) + j + 2) := by ring
      _ ≤ ((1 - r * c) * ((j : ℝ) + 2)) * ((a : ℝ) + j + 2) := by gcongr
      _ = (1 - r * c) * (((j : ℝ) + 2) * ((a : ℝ) + j + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcut hε.le
  have hL : (boundary c (j + 1) : ℝ) ≤ c * n + ((j : ℝ) + 2) := by
    rw [boundary, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have h := Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg n))
    change (⌈c * (n : ℝ)⌉₊ : ℝ) + ((j : ℝ) + 1) ≤ _
    linarith
  rw [rank_on_frozen hc (cut_lt_boundary hc j).le le_rfl,
    rank_on_free (boundary_lt_cut c j).le le_rfl, Nat.cast_add,
    Nat.cast_sub (boundary_lt_cut c j).le]
  change _ ≤ (rank (active c) a : ℝ) + (n - (a : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left hL hr
  have h₂ := mul_le_mul_of_nonneg_right hr₁ (by positivity : 0 ≤ (j : ℝ) + 2)
  linarith [Nat.cast_nonneg (α := ℝ) (rank (active c) a)]

private theorem density {c r : ℝ} (hc : 2 ≤ c) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hrc : r * c < 1) : ∀ᶠ n in atTop, r * ((n : ℕ) : ℝ) ≤ rank (active c) n := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (endpoint_density hc hr hr₁ hrc)
  filter_upwards [eventually_ge_atTop (boundary c (J + 1))] with n hn
  obtain ⟨j, hj₀, hj₁⟩ := stage_exists hc n
  have hj : J < j := by
    by_contra! h
    exact (not_lt_of_ge (((boundary_strictMono hc).monotone (Nat.succ_le_succ h)).trans hn)) hj₁
  by_cases h : n ≤ cutAt c j
  · have hstart : r * (boundary c j : ℝ) ≤ rank (active c) (boundary c j) := by
      cases j with
      | zero => omega
      | succ j => exact hJ j (by omega)
    rw [rank_on_free hj₀ h, Nat.cast_add, Nat.cast_sub hj₀]
    have hh := mul_le_mul_of_nonneg_right hr₁
      (sub_nonneg.mpr (by exact_mod_cast hj₀ : (boundary c j : ℝ) ≤ n))
    linarith
  · rw [rank_on_frozen hc (le_of_not_ge h) hj₁.le,
      ← rank_on_frozen hc (cut_lt_boundary hc j).le le_rfl]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hj₁.le) hr).trans (hJ j hj.le)

private theorem scale_rpow (n : ℕ) : scale n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [scale_eq_inv, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]

private theorem scale_rank_le (mask : ℕ → Bool) {r : ℝ} (hr₁ : r ≤ 1) {N : ℕ}
    (hN : ∀ n ≥ N, r * (n : ℝ) ≤ rank mask n) (n : ℕ) :
    scale (rank mask n) ≤ (2 : ℝ) ^ (N + 1) * scale (n + 1) ^ r := by
  have h : r * ((n : ℝ) + 1) ≤ (rank mask n : ℝ) + ((N : ℝ) + 1) := by
    by_cases hn : N ≤ n
    · linarith [hN n hn, Nat.cast_nonneg (α := ℝ) N]
    · have hn' : (n : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hn)
      nlinarith [mul_le_mul_of_nonneg_right hr₁ (by positivity : 0 ≤ (n : ℝ) + 1),
        Nat.cast_nonneg (α := ℝ) (rank mask n)]
  rw [scale_rpow (rank mask n), scale_rpow (n + 1), ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_natCast (2 : ℝ) (N + 1), ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- Deleting the zero blocks is Hölder for any exponent below the lower free-digit density. -/
private theorem decode_bound (mask : ℕ → Bool) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {N : ℕ}
    (hN : ∀ n ≥ N, r * (n : ℝ) ≤ rank mask n) (a b : Digits) :
    |Real.ofDigits a - Real.ofDigits b| ≤
      (3 * (2 : ℝ) ^ (N + 1)) * |encode mask a - encode mask b| ^ r := by
  let δ := |encode mask a - encode mask b|
  have hδ₀ : 0 ≤ δ := abs_nonneg _
  have hδ₁ : δ ≤ 1 := by
    unfold δ encode
    simpa only [sub_zero] using (abs_sub_le_of_le_of_le
      (Real.ofDigits_nonneg (insertZeros mask a)) (Real.ofDigits_le_one _)
      (Real.ofDigits_nonneg (insertZeros mask b)) (Real.ofDigits_le_one _))
  have hbound (n : ℕ) (hn : δ ≤ scale n) :
      |Real.ofDigits a - Real.ofDigits b| ≤ (3 * (2 : ℝ) ^ (N + 1)) * scale (n + 1) ^ r :=
    (decode_at_scale mask a b n hn).trans (by have h := scale_rank_le mask hr₁ hN n; linarith)
  change _ ≤ _ * δ ^ r
  rcases hδ₀.eq_or_lt with hzero | hpos
  · rw [← hzero, Real.zero_rpow hr.ne', mul_zero]
    have ht := ((scale_tendsto.comp (tendsto_add_atTop_nat 1)).rpow_const_nhds_zero hr).const_mul
      (3 * (2 : ℝ) ^ (N + 1))
    have hh := ge_of_tendsto ht (Eventually.of_forall fun n ↦
      hbound n (hzero.symm.trans_le (scale_pos n).le))
    simpa using hh
  · have hex : ∃ n, scale n < δ := (scale_tendsto.eventually (gt_mem_nhds hpos)).exists
    cases hn : Nat.find hex with
    | zero =>
      have hh := Nat.find_spec hex
      rw [hn] at hh
      exact False.elim ((not_lt_of_ge hδ₁) (by simpa [scale] using hh))
    | succ n =>
      have hn₀ := Nat.find_spec hex
      rw [hn] at hn₀
      have hn₁ := le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex))
      exact (hbound n hn₁).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (scale_pos _).le hn₀.le hr.le) (by positivity))

private noncomputable def decodeCoordinate (mask : ℕ → Bool) (x : ℝ) : ℝ :=
  Real.ofDigits (Function.invFun (encode mask) x)

private theorem decodeCoordinate_encode (mask : ℕ → Bool) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    {N : ℕ} (hN : ∀ n ≥ N, r * (n : ℝ) ≤ rank mask n) (a : Digits) :
    decodeCoordinate mask (encode mask a) = Real.ofDigits a := by
  have h := decode_bound mask hr hr₁ hN (Function.invFun (encode mask) (encode mask a)) a
  have he : encode mask (Function.invFun (encode mask) (encode mask a)) = encode mask a :=
    Function.invFun_eq ⟨a, rfl⟩
  rw [he, sub_self, abs_zero, Real.zero_rpow hr.ne', mul_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

private noncomputable def vectorEncode (mask : ℕ → Bool) (d : ℕ) (a : Fin d → Digits) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ encode mask (a i))

private noncomputable def exampleSet (c : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  range (vectorEncode (active c) d)

private theorem isCompact_exampleSet (c : ℝ) (d : ℕ) : IsCompact (exampleSet c d) := by
  refine isCompact_range ?_
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ (continuous_encode _).comp (continuous_apply i))

private theorem lower_dimension {c : ℝ} {d : ℕ} (hc : 2 ≤ c) {r : ℝ≥0}
    (hr : 0 < r) (hr₁ : (r : ℝ) ≤ 1) (hrc : (r : ℝ) * c < 1) :
    (d : ℝ≥0∞) * (r : ℝ≥0∞) ≤ dimH (exampleSet c d) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (density hc r.coe_nonneg hr₁ hrc)
  let decode : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun x i ↦ decodeCoordinate (active c) (x i)
  let C : ℝ≥0 := ⟨3 * (2 : ℝ) ^ (N + 1), by positivity⟩
  have hd (a : Fin d → Digits) (i : Fin d) :
      decode (vectorEncode (active c) d a) i = Real.ofDigits (a i) :=
    decodeCoordinate_encode (active c) (by exact_mod_cast hr) hr₁ hN (a i)
  have holder : HolderOnWith C r decode (exampleSet c d) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [edist_dist, edist_dist]
    have hdist :
        dist (decode (vectorEncode (active c) d a)) (decode (vectorEncode (active c) d b)) ≤
        (C : ℝ) * dist (vectorEncode (active c) d a) (vectorEncode (active c) d b) ^ (r : ℝ) := by
      apply (dist_pi_le_iff (by positivity)).2
      intro i
      rw [hd, hd, Real.dist_eq]
      refine (decode_bound (active c) (by exact_mod_cast hr) hr₁ hN (a i) (b i)).trans ?_
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) ?_ r.coe_nonneg) C.coe_nonneg
      simpa only [Real.dist_eq, vectorEncode, WithLp.ofLp_toLp] using
        (PiLp.dist_apply_le (vectorEncode (active c) d a) (vectorEncode (active c) d b) i)
    simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg] using ENNReal.ofReal_le_ofReal hdist
  let center : Fin d → ℝ := fun _ ↦ 1 / 2
  have cover : ball center (1 / 2) ⊆ decode '' exampleSet c d := by
    intro y hy
    have hy' (i : Fin d) : y i ∈ Icc (0 : ℝ) 1 := by
      have hh := (dist_le_pi_dist y center i).trans_lt (mem_ball.mp hy)
      rw [Real.dist_eq] at hh
      change |y i - 1 / 2| < 1 / 2 at hh
      obtain ⟨hl, hu⟩ := abs_lt.mp hh
      exact ⟨by linarith, by linarith⟩
    choose a _ ha using fun i ↦ Real.ofDigits_SurjOn (by decide : 1 < 2) (hy' i)
    exact ⟨vectorEncode (active c) d a, mem_range_self a, funext fun i ↦ (hd a i).trans (ha i)⟩
  have h := (dimH_mono cover).trans (holder.dimH_image_le hr)
  rw [Real.dimH_ball_pi_fin _ (by norm_num), ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast hr.ne')) (Or.inl ENNReal.coe_ne_top)] at h
  exact h

private noncomputable def latticePoint {d : ℕ} (n : ℕ) (u : Fin d → Fin (2 ^ n)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ scale n * ((u i).val : ℝ))

private theorem dist_le_card_mul {d : ℕ} (hd : 1 ≤ d) (x y : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, dist (x i) (y i) ≤ R) : dist x y ≤ d * R := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [PiLp.dist_sq_eq_of_L2]
  calc
    ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _ : Fin d, R ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ dist_nonneg hR).mpr (h i)
    _ = (d : ℝ) * R ^ 2 := by simp
    _ ≤ ((d : ℝ) * R) ^ 2 := by
      have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg R)

private theorem latticeApprox {c : ℝ} {d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) (j : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ exampleSet c d) :
    ∃ u : Fin d → Fin (2 ^ cutAt c j),
      dist x (latticePoint (cutAt c j) u) ≤ d * scale (boundary c (j + 1)) := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨fun i ↦ ⟨binaryPrefix (insertZeros (active c) (a i)) (cutAt c j), prefix_lt _ _⟩, ?_⟩
  apply dist_le_card_mul hd _ _ (scale_pos _).le
  intro i
  change |Real.ofDigits (insertZeros (active c) (a i)) -
    scale (cutAt c j) * (binaryPrefix (insertZeros (active c) (a i)) (cutAt c j) : ℝ)| ≤ _
  apply prefix_freeze _ (cut_lt_boundary hc j).le
  intro k hk₀ hk₁
  simp [insertZeros, active_frozen hc hk₀ hk₁]

private theorem bound_cut_mul_scale {c : ℝ} {d : ℕ} (s : ℝ≥0) (hcs : c * (s : ℝ) = d)
    (j : ℕ) : (2 : ℝ) ^ (cutAt c j * d) * scale (boundary c (j + 1)) ^ (s : ℝ) ≤ 1 := by
  rw [← Real.rpow_natCast (2 : ℝ) (cutAt c j * d), scale_rpow,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  have h := mul_le_mul_of_nonneg_right (boundary_lower c j) s.coe_nonneg
  push_cast
  calc
    _ = c * (cutAt c j : ℝ) * (s : ℝ) - (boundary c (j + 1) : ℝ) * (s : ℝ) := by
      rw [show c * (cutAt c j : ℝ) * (s : ℝ) = (cutAt c j : ℝ) * (c * (s : ℝ)) by ring, hcs]
      ring
    _ ≤ 0 := sub_nonpos.mpr h

private theorem upper_dimension {c : ℝ} {d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d)
    (s : ℝ≥0) (hcs : c * (s : ℝ) = d) : dimH (exampleSet c d) ≤ (s : ℝ≥0∞) := by
  let rad (j : ℕ) := (d : ℝ) * scale (boundary c (j + 1))
  let T (j : ℕ) (u : Fin d → Fin (2 ^ cutAt c j)) := closedBall (latticePoint (cutAt c j) u) (rad j)
  have hcover (j : ℕ) : exampleSet c d ⊆ ⋃ u, T j u := by
    intro x hx
    obtain ⟨u, hu⟩ := latticeApprox hc hd j hx
    exact mem_iUnion.mpr ⟨u, mem_closedBall.mpr hu⟩
  have hdiam (j : ℕ) (u : Fin d → Fin (2 ^ cutAt c j)) :
      ediam (T j u) ≤ ENNReal.ofReal (2 * rad j) := by
    apply ediam_le_iff.mpr
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((dist_triangle_right x y _).trans (by
      have h₁ : dist x (latticePoint (cutAt c j) u) ≤ rad j := mem_closedBall.mp hx
      have h₂ : dist y (latticePoint (cutAt c j) u) ≤ rad j := mem_closedBall.mp hy
      linarith))
  have hrad : Tendsto (fun j ↦ ENNReal.ofReal (2 * rad j)) atTop (𝓝 0) := by
    have hB : Tendsto (fun j ↦ boundary c (j + 1)) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (boundary_ge hc (j + 1))) tendsto_id
    simpa only [ENNReal.ofReal_zero, mul_zero, Function.comp_apply, rad] using
      ENNReal.tendsto_ofReal (((scale_tendsto.comp hB).const_mul (d : ℝ)).const_mul 2)
  have hcost (j : ℕ) : ∑ u, ediam (T j u) ^ (s : ℝ) ≤ ENNReal.ofReal ((2 * d : ℝ) ^ (s : ℝ)) := by
    calc
      _ ≤ ∑ _ : Fin d → Fin (2 ^ cutAt c j), (ENNReal.ofReal (2 * rad j)) ^ (s : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ ENNReal.rpow_le_rpow (hdiam j u) s.coe_nonneg
      _ = ENNReal.ofReal ((2 : ℝ) ^ (cutAt c j * d) * (2 * rad j) ^ (s : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← pow_mul,
          ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ 2 * rad j from
            mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg d) (scale_pos _).le))
            s.coe_nonneg,
          ← ENNReal.ofReal_natCast (2 ^ (cutAt c j * d)),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg (2 ^ (cutAt c j * d)))]
        push_cast
        rfl
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 2 * rad j = (2 * d : ℝ) * scale (boundary c (j + 1)) by simp [rad, mul_assoc],
          Real.mul_rpow (by positivity) (scale_pos _).le, mul_left_comm]
        exact mul_le_of_le_one_right (by positivity) (bound_cut_mul_scale s hcs j)
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
  let _ : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (2 * d : ℝ) ^ (s : ℝ))) ?_
  refine (Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) (exampleSet c d) _ hrad T
    (Eventually.of_forall hdiam) (Eventually.of_forall hcover)).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb
  obtain ⟨j, hj⟩ := hb.exists
  exact hj.trans (hcost j)

private theorem lattice_dist {d : ℕ} (n : ℕ) (u v : Fin d → Fin (2 ^ n)) :
    ∃ k : Fin (d * (2 ^ n) ^ 2 + 1),
      dist (latticePoint n u) (latticePoint n v) = scale n * Real.sqrt (k.val : ℝ) := by
  let δ (i : Fin d) : ℤ := (u i).val - (v i).val
  let z : ℤ := ∑ i, δ i ^ 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hδ (i : Fin d) : |δ i| ≤ (2 ^ n : ℤ) := by
    have hu : ((u i).val : ℤ) < ((2 : ℤ) ^ n) := by exact_mod_cast (u i).isLt
    have hv : ((v i).val : ℤ) < ((2 : ℤ) ^ n) := by exact_mod_cast (v i).isLt
    dsimp [δ]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hz' : z ≤ (d : ℤ) * (2 ^ n) ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin d, ((2 : ℤ) ^ n) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs (δ i)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hδ i)
      _ = _ := by simp
  have hk : z.toNat ≤ d * (2 ^ n) ^ 2 := by
    have hh : (z.toNat : ℤ) ≤ (d : ℤ) * (2 ^ n) ^ 2 := by rwa [Int.toNat_of_nonneg hz]
    exact_mod_cast hh
  refine ⟨⟨z.toNat, Nat.lt_succ_of_le hk⟩, ?_⟩
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (scale_pos n).le (Real.sqrt_nonneg _))).mp
  rw [PiLp.dist_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ = ∑ i, scale n ^ 2 * ((δ i : ℤ) : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      change |scale n * ((u i).val : ℝ) - scale n * ((v i).val : ℝ)| ^ 2 = _
      rw [sq_abs]
      push_cast [δ]
      ring
    _ = scale n ^ 2 * (z.toNat : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      have hcast : ((z.toNat : ℤ) : ℝ) = (z : ℝ) := by rw [Int.toNat_of_nonneg hz]
      rw [← Int.cast_natCast, hcast]
      simp [z]

private theorem volume_distanceSet {c : ℝ} {d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) :
    volume (FalconerDistanceSet.distanceSet (exampleSet c d)) = 0 := by
  let L (j : ℕ) := boundary c (j + 1)
  let q (j : ℕ) := cutAt c j
  let T (j : ℕ) (k : Fin (d * (2 ^ q j) ^ 2 + 1)) :=
    closedBall (scale (q j) * Real.sqrt (k.val : ℝ)) (2 * d * scale (L j))
  have hcover (j : ℕ) : FalconerDistanceSet.distanceSet (exampleSet c d) ⊆ ⋃ k, T j k := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨u, hu⟩ := latticeApprox hc hd j hx
    obtain ⟨v, hv⟩ := latticeApprox hc hd j hy
    obtain ⟨k, hk⟩ := lattice_dist (q j) u v
    refine mem_iUnion.mpr ⟨k, mem_closedBall.mpr ?_⟩
    rw [← hk]
    exact (dist_dist_dist_le x y _ _).trans (by dsimp [L] at *; linarith)
  have hcost (j : ℕ) : volume (FalconerDistanceSet.distanceSet (exampleSet c d)) ≤
      ENNReal.ofReal ((d + 1 : ℝ) * (4 * d) * scale (j + 1)) := by
    refine ((measure_mono (hcover j)).trans (measure_iUnion_fintype_le volume (T j))).trans ?_
    have hcanc : ((2 : ℝ) ^ q j) ^ 2 * scale (2 * q j + (j + 1)) = scale (j + 1) := by
      rw [scale_eq_inv (2 * q j + (j + 1)), scale_eq_inv (j + 1), pow_add,
        show 2 * q j = q j * 2 by omega, pow_mul]
      field_simp
    have hpow : scale (L j) ≤ scale (2 * q j + (j + 1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (boundary_extra hc j)
    have hcard : (d : ℝ) * ((2 : ℝ) ^ q j) ^ 2 + 1 ≤ (d + 1 : ℝ) * ((2 : ℝ) ^ q j) ^ 2 := by
      have h : 1 ≤ (2 : ℝ) ^ q j := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg ((2 : ℝ) ^ q j - 1)]
    simp only [T, Real.volume_closedBall, Finset.sum_const, Fintype.card_fin, Finset.card_univ,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast (d * (2 ^ q j) ^ 2 + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (d * (2 ^ q j) ^ 2 + 1))]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    calc
      _ ≤ ((d + 1 : ℝ) * ((2 : ℝ) ^ q j) ^ 2) * (2 * (2 * d * scale (L j))) := by
        exact mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (scale_pos _).le))
      _ = (d + 1 : ℝ) * (4 * d) * (((2 : ℝ) ^ q j) ^ 2 * scale (L j)) := by ring
      _ ≤ (d + 1 : ℝ) * (4 * d) * (((2 : ℝ) ^ q j) ^ 2 * scale (2 * q j + (j + 1))) := by gcongr
      _ = _ := by rw [hcanc]
  have hl :
      Tendsto (fun j ↦ ENNReal.ofReal ((d + 1 : ℝ) * (4 * d) * scale (j + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] using
      ENNReal.tendsto_ofReal ((scale_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul
        ((d + 1 : ℝ) * (4 * d)))
  exact le_antisymm (ge_of_tendsto hl (Eventually.of_forall hcost)) bot_le

@[expose] public section

/-- **Statement of Falconer's measure-zero distance set examples.** This is the proposition
that for every integer $d \ge 2$ and every $s$ with $0 \le s \le d/2$, there is a compact set
$E \subseteq \mathbb{R}^d$ of Hausdorff dimension exactly $s$ whose distance set
$\{\|x - y\| : x, y \in E\}$ has one-dimensional Lebesgue measure zero.

Source: GIOW, arXiv:1808.09346v1, introduction line 76. Dimensions use actual
Hausdorff dimension and distance sets use actual one-dimensional Lebesgue measure. -/
def falconer1985LatticeExamples : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ≥0∞, s ≤ (d : ℝ≥0∞) / 2 →
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E ∧
      dimH E = s ∧ volume (FalconerDistanceSet.distanceSet E) = 0

/-- **Falconer's measure-zero distance set examples.** For every integer $d \ge 2$ and every
$s$ with $0 \le s \le d/2$, there is a compact set $E \subseteq \mathbb{R}^d$ of Hausdorff
dimension exactly $s$ whose distance set $\{\|x - y\| : x, y \in E\}$ has one-dimensional
Lebesgue measure zero.

Source: GIOW, arXiv:1808.09346v1, endpoint-inclusive lattice report, line 76. -/
theorem falconer1985LatticeExamples_holds : falconer1985LatticeExamples := by
  intro d hd s hs
  by_cases hs₀ : s = 0
  · subst s
    exact ⟨{0}, isCompact_singleton, dimH_singleton _,
      by simp [FalconerDistanceSet.distanceSet_singleton]⟩
  have hd₁ : 1 ≤ d := by omega
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hhalf : (d : ℝ≥0∞) / 2 = ((↑((d : ℝ≥0) / 2)) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_natCast, ENNReal.coe_two] using
      (ENNReal.coe_div (p := (d : ℝ≥0)) (by norm_num : (2 : ℝ≥0) ≠ 0)).symm
  have hstop : s ≠ ⊤ := ne_of_lt (hs.trans_lt (hhalf.trans_lt ENNReal.coe_lt_top))
  let u := s.toNNReal
  have hsu : (u : ℝ≥0∞) = s := ENNReal.coe_toNNReal hstop
  have hu : 0 < (u : ℝ) := by
    have h : 0 < (u : ℝ≥0∞) := hsu ▸ bot_lt_iff_ne_bot.mpr hs₀
    exact_mod_cast h
  have hsu' : (u : ℝ) ≤ (d : ℝ) / 2 := by
    have hh : u ≤ (d : ℝ≥0) / 2 := ENNReal.coe_le_coe.mp (hsu.trans_le (hs.trans_eq hhalf))
    exact_mod_cast hh
  let c : ℝ := (d : ℝ) / (u : ℝ)
  have hc : 2 ≤ c := (le_div_iff₀ hu).mpr (by linarith)
  refine ⟨exampleSet c d, isCompact_exampleSet c d, le_antisymm ?_ ?_, volume_distanceSet hc hd₁⟩
  · rw [← hsu]
    exact upper_dimension hc hd₁ u (div_mul_cancel₀ _ hu.ne')
  · apply le_of_forall_lt_imp_le_of_dense
    intro t ht
    by_cases ht₀ : t = 0
    · simp [ht₀]
    lift t to ℝ≥0 using (ht.trans_le le_top).ne
    have ht' : (t : ℝ) < (u : ℝ) := by exact_mod_cast (ht.trans_eq hsu.symm)
    have htpos : 0 < (t : ℝ) := by
      have hp : 0 < (t : ℝ≥0∞) := bot_lt_iff_ne_bot.mpr ht₀
      exact_mod_cast hp
    let r : ℝ≥0 := t / (d : ℝ≥0)
    have hr : 0 < r := by
      dsimp [r]
      exact div_pos (by exact_mod_cast htpos) (by exact_mod_cast hd')
    have hrc : (r : ℝ) * c < 1 := by
      have he : (r : ℝ) * c = (t : ℝ) / (u : ℝ) := by
        simp only [r, c, NNReal.coe_div, NNReal.coe_natCast]
        field_simp
      rw [he, div_lt_one hu]
      exact ht'
    have hr₁ : (r : ℝ) ≤ 1 := by nlinarith [mul_nonneg r.coe_nonneg (show 0 ≤ c - 1 by linarith)]
    have hl := lower_dimension (d := d) hc hr hr₁ hrc
    have hm : (d : ℝ≥0∞) * (r : ℝ≥0∞) = t := by
      norm_cast
      dsimp [r]
      exact mul_div_cancel₀ _ (by exact_mod_cast hd'.ne')
    exact hm ▸ hl

end

end FalconerDistanceSetWanted
