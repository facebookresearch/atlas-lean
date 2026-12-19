/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Exact denominators in the finite prime-power count -/

namespace MetaMathlibExt
open Finset
private def pk (x k : ℕ) :=
  (x.primesLE.filter (fun p ↦ p ^ k ≤ x)).card

private def J (b : ℕ) (f : ℕ → ℚ) (j : ℕ) :=
  ∑ i ∈ range (b / j), f (j * (i + 1)) / (i + 1 : ℕ)

private def inverse (b : ℕ) (f : ℕ → ℚ) :=
  ∑ j ∈ range b, (ArithmeticFunction.moebius (j + 1) : ℚ) * J b f (j + 1) / (j + 1 : ℕ)

private theorem mu (j : ℕ) (h : j < 14) :
    ArithmeticFunction.moebius j = ![0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1] ⟨j, h⟩ := by
  exact
    (by decide +kernel :
        ∀ i : Fin 14,
          ArithmeticFunction.moebius i.val =
            ![0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1] i)
      ⟨j, h⟩

private theorem inv1 (f : ℕ → ℚ) : inverse 1 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide)]

private theorem inv2 (f : ℕ → ℚ) : inverse 2 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide)]; ring

private theorem inv3 (f : ℕ → ℚ) : inverse 3 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide)];
  ring

private theorem inv4 (f : ℕ → ℚ) : inverse 4 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide)];
  ring

private theorem inv5 (f : ℕ → ℚ) : inverse 5 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide)];
  ring

private theorem inv6 (f : ℕ → ℚ) : inverse 6 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide)];
  ring

private theorem inv7 (f : ℕ → ℚ) : inverse 7 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide), mu 7 (by decide)];
  ring

private theorem inv8 (f : ℕ → ℚ) : inverse 8 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide), mu 7 (by decide),
    mu 8 (by decide)];
  ring

private theorem inv9 (f : ℕ → ℚ) : inverse 9 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide), mu 7 (by decide),
    mu 8 (by decide), mu 9 (by decide)];
  ring

private theorem inv10 (f : ℕ → ℚ) : inverse 10 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide), mu 7 (by decide),
    mu 8 (by decide), mu 9 (by decide), mu 10 (by decide)];
  ring

private theorem inv11 (f : ℕ → ℚ) : inverse 11 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide), mu 7 (by decide),
    mu 8 (by decide), mu 9 (by decide), mu 10 (by decide), mu 11 (by decide)];
  ring

private theorem inv12 (f : ℕ → ℚ) : inverse 12 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide), mu 7 (by decide),
    mu 8 (by decide), mu 9 (by decide), mu 10 (by decide), mu 11 (by decide),
    mu 12 (by decide)];
  ring

private theorem inv13 (f : ℕ → ℚ) : inverse 13 f = f 1 := by
  norm_num [inverse, J, Finset.sum_range_succ, mu 1 (by decide), mu 2 (by decide),
    mu 3 (by decide), mu 4 (by decide), mu 5 (by decide), mu 6 (by decide), mu 7 (by decide),
    mu 8 (by decide), mu 9 (by decide), mu 10 (by decide), mu 11 (by decide),
    mu 12 (by decide), mu 13 (by decide)];
  ring

private theorem inv (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 13) (f : ℕ → ℚ) : inverse b f = f 1 := by
  interval_cases b
  · exact inv1 _
  · exact inv2 _
  · exact inv3 _
  · exact inv4 _
  · exact inv5 _
  · exact inv6 _
  · exact inv7 _
  · exact inv8 _
  · exact inv9 _
  · exact inv10 _
  · exact inv11 _
  · exact inv12 _
  · exact inv13 _

private def small : Finset ℕ :=
  { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97 }

private theorem small_eq : small = (100 : ℕ).primesLE := by decide +kernel

private def proper (x : ℕ) (k : ℕ) :=
  (small.filter (fun p ↦ p ^ k ≤ x)).card

private theorem bounded (x k : ℕ) (hi : x ≤ 10000) (k2 : 2 ≤ k) : pk x k = proper x k := by
  unfold pk proper; rw [small_eq]; congr 1; ext p; simp only [mem_filter, Nat.mem_primesLE];
  constructor
  · rintro ⟨⟨_, pp⟩, h⟩;
    have sq : p ^ 2 ≤ p ^ k := pow_right_mono₀ (by have := pp.two_le; omega) k2
    exact ⟨⟨by nlinarith, pp⟩, h⟩
  · rintro ⟨⟨_, pp⟩, h⟩; exact ⟨⟨(Nat.le_pow (by omega : 0 < k)).trans h, pp⟩, h⟩

private theorem first (x : ℕ) : pk x 1 = x.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]; unfold pk; congr 1; apply filter_true_of_mem;
  intro p hp; simpa only [pow_one] using (Nat.mem_primesLE.mp hp).1

private def cor (x : ℕ) : ℚ :=
  ∑ i ∈ range 12, (proper x (i + 2) : ℚ) / (i + 2 : ℕ)

private theorem logbounds (x : ℕ) (hx : 2 ≤ x) (hi : x ≤ 10000) : 1 ≤ x.log2 ∧ x.log2 ≤ 13 := by
  have h : x ≠ 0 := by omega
  exact
    ⟨(Nat.le_log2 h).mpr hx, Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (by omega : x < 16384))⟩

private theorem separate (x : ℕ) (hx : 2 ≤ x) (hi : x ≤ 10000) :
    J x.log2 (fun k ↦ (pk x k : ℚ)) 1 = (x.primeCounting : ℚ) + cor x := by
  obtain ⟨lo, high⟩ := logbounds x hx hi
  unfold J; rw [Nat.div_one, ← Nat.sub_add_cancel lo, Finset.sum_range_succ'];
  simp only [one_mul, zero_add, Nat.cast_one, div_one, first]; rw [add_comm]; congr 1
  unfold cor;
  calc
    _ = ∑ i ∈ range (x.log2 - 1), (proper x (i + 2) : ℚ) / (i + 2 : ℕ) := by
      apply sum_congr rfl; intro i _; rw [bounded x (i + 2) hi (by omega)]
    _ = _ := by
      apply sum_subset (range_subset_range.mpr (by omega)); intro i _ h
      have lk : x.log2 < i + 2 := by simp only [mem_range] at h; omega
      have zero : (small.filter fun p ↦ p ^ (i + 2) ≤ x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro p hp; obtain ⟨sp, hp⟩ := mem_filter.mp hp;
        rw [small_eq] at sp
        exact
          (Nat.log2_lt (by omega)).mp lk |>.not_ge
            ((Nat.pow_le_pow_left (Nat.mem_primesLE.mp sp).2.two_le _).trans hp)
      simp [proper, zero]

private theorem mono : Monotone cor := by
  intro a b h; unfold cor; apply sum_le_sum
  intro i _; apply div_le_div_of_nonneg_right _ (by positivity); apply Nat.cast_le.mpr;
  apply Finset.card_le_card; intro p hp;
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, le_trans (mem_filter.mp hp).2 h⟩

private def lo : Fin 52 → ℕ :=
  ![2, 4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512,
    529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 2809,
    3125, 3481, 3721, 4096, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 8192, 9409]

private def hi : Fin 52 → ℕ :=
  ![3, 7, 8, 15, 24, 26, 31, 48, 63, 80, 120, 124, 127, 168, 242, 255, 288, 342, 360, 511,
    528, 624, 728, 840, 960, 1023, 1330, 1368, 1680, 1848, 2047, 2186, 2196, 2208, 2400, 2808,
    3124, 3480, 3720, 4095, 4488, 4912, 5040, 5328, 6240, 6560, 6858, 6888, 7920, 8191, 9408,
    10000]

private def val : Fin 52 → ℚ :=
  ![(0 / 1 : ℚ), (1 / 2 : ℚ), (5 / 6 : ℚ), (4 / 3 : ℚ), (19 / 12 : ℚ), (25 / 12 : ℚ),
    (29 / 12 : ℚ), (157 / 60 : ℚ), (187 / 60 : ℚ), (197 / 60 : ℚ), (53 / 15 : ℚ),
    (121 / 30 : ℚ), (131 / 30 : ℚ), (947 / 210 : ℚ), (526 / 105 : ℚ), (547 / 105 : ℚ),
    (4481 / 840 : ℚ), (4901 / 840 : ℚ), (1727 / 280 : ℚ), (1867 / 280 : ℚ),
    (17083 / 2520 : ℚ), (18343 / 2520 : ℚ), (18973 / 2520 : ℚ), (19393 / 2520 : ℚ),
    (20653 / 2520 : ℚ), (21913 / 2520 : ℚ), (4433 / 504 : ℚ), (4601 / 504 : ℚ),
    (4853 / 504 : ℚ), (5105 / 504 : ℚ), (5357 / 504 : ℚ), (59431 / 5544 : ℚ),
    (60223 / 5544 : ℚ), (62071 / 5544 : ℚ), (64843 / 5544 : ℚ), (66229 / 5544 : ℚ),
    (69001 / 5544 : ℚ), (350549 / 27720 : ℚ), (364409 / 27720 : ℚ), (378269 / 27720 : ℚ),
    (380579 / 27720 : ℚ), (394439 / 27720 : ℚ), (403679 / 27720 : ℚ), (417539 / 27720 : ℚ),
    (431399 / 27720 : ℚ), (445259 / 27720 : ℚ), (112181 / 6930 : ℚ), (114491 / 6930 : ℚ),
    (58978 / 3465 : ℚ), (121421 / 6930 : ℚ), (1585403 / 90090 : ℚ), (815224 / 45045 : ℚ)]

private theorem extrema (i : Fin 52) : cor (lo i) = val i ∧ cor (hi i) = val i := by
  exact (by decide +kernel : ∀ i : Fin 52, cor (lo i) = val i ∧ cor (hi i) = val i) i

private theorem cover (x : ℕ) (hx : 2 ≤ x) (hX : x ≤ 10000) :
    ∃ i : Fin 52, lo i ≤ x ∧ x ≤ hi i := by
  by_cases h26 : x < 1024
  · by_cases h13 : x < 128
    · by_cases h6 : x < 27
      · by_cases h3 : x < 9
        · by_cases h1 : x < 4
          · exact ⟨0, (by change 2 ≤ x; omega), (by change x ≤ 3; omega)⟩
          · by_cases h2 : x < 8
            · exact ⟨1, (by change 4 ≤ x; omega), (by change x ≤ 7; omega)⟩
            · exact ⟨2, (by change 8 ≤ x; omega), (by change x ≤ 8; omega)⟩
        · by_cases h4 : x < 16
          · exact ⟨3, (by change 9 ≤ x; omega), (by change x ≤ 15; omega)⟩
          · by_cases h5 : x < 25
            · exact ⟨4, (by change 16 ≤ x; omega), (by change x ≤ 24; omega)⟩
            · exact ⟨5, (by change 25 ≤ x; omega), (by change x ≤ 26; omega)⟩
      · by_cases h9 : x < 64
        · by_cases h7 : x < 32
          · exact ⟨6, (by change 27 ≤ x; omega), (by change x ≤ 31; omega)⟩
          · by_cases h8 : x < 49
            · exact ⟨7, (by change 32 ≤ x; omega), (by change x ≤ 48; omega)⟩
            · exact ⟨8, (by change 49 ≤ x; omega), (by change x ≤ 63; omega)⟩
        · by_cases h11 : x < 121
          · by_cases h10 : x < 81
            · exact ⟨9, (by change 64 ≤ x; omega), (by change x ≤ 80; omega)⟩
            · exact ⟨10, (by change 81 ≤ x; omega), (by change x ≤ 120; omega)⟩
          · by_cases h12 : x < 125
            · exact ⟨11, (by change 121 ≤ x; omega), (by change x ≤ 124; omega)⟩
            · exact ⟨12, (by change 125 ≤ x; omega), (by change x ≤ 127; omega)⟩
    · by_cases h19 : x < 361
      · by_cases h16 : x < 256
        · by_cases h14 : x < 169
          · exact ⟨13, (by change 128 ≤ x; omega), (by change x ≤ 168; omega)⟩
          · by_cases h15 : x < 243
            · exact ⟨14, (by change 169 ≤ x; omega), (by change x ≤ 242; omega)⟩
            · exact ⟨15, (by change 243 ≤ x; omega), (by change x ≤ 255; omega)⟩
        · by_cases h17 : x < 289
          · exact ⟨16, (by change 256 ≤ x; omega), (by change x ≤ 288; omega)⟩
          · by_cases h18 : x < 343
            · exact ⟨17, (by change 289 ≤ x; omega), (by change x ≤ 342; omega)⟩
            · exact ⟨18, (by change 343 ≤ x; omega), (by change x ≤ 360; omega)⟩
      · by_cases h22 : x < 625
        · by_cases h20 : x < 512
          · exact ⟨19, (by change 361 ≤ x; omega), (by change x ≤ 511; omega)⟩
          · by_cases h21 : x < 529
            · exact ⟨20, (by change 512 ≤ x; omega), (by change x ≤ 528; omega)⟩
            · exact ⟨21, (by change 529 ≤ x; omega), (by change x ≤ 624; omega)⟩
        · by_cases h24 : x < 841
          · by_cases h23 : x < 729
            · exact ⟨22, (by change 625 ≤ x; omega), (by change x ≤ 728; omega)⟩
            · exact ⟨23, (by change 729 ≤ x; omega), (by change x ≤ 840; omega)⟩
          · by_cases h25 : x < 961
            · exact ⟨24, (by change 841 ≤ x; omega), (by change x ≤ 960; omega)⟩
            · exact ⟨25, (by change 961 ≤ x; omega), (by change x ≤ 1023; omega)⟩
  · by_cases h39 : x < 3721
    · by_cases h32 : x < 2187
      · by_cases h29 : x < 1681
        · by_cases h27 : x < 1331
          · exact ⟨26, (by change 1024 ≤ x; omega), (by change x ≤ 1330; omega)⟩
          · by_cases h28 : x < 1369
            · exact ⟨27, (by change 1331 ≤ x; omega), (by change x ≤ 1368; omega)⟩
            · exact ⟨28, (by change 1369 ≤ x; omega), (by change x ≤ 1680; omega)⟩
        · by_cases h30 : x < 1849
          · exact ⟨29, (by change 1681 ≤ x; omega), (by change x ≤ 1848; omega)⟩
          · by_cases h31 : x < 2048
            · exact ⟨30, (by change 1849 ≤ x; omega), (by change x ≤ 2047; omega)⟩
            · exact ⟨31, (by change 2048 ≤ x; omega), (by change x ≤ 2186; omega)⟩
      · by_cases h35 : x < 2401
        · by_cases h33 : x < 2197
          · exact ⟨32, (by change 2187 ≤ x; omega), (by change x ≤ 2196; omega)⟩
          · by_cases h34 : x < 2209
            · exact ⟨33, (by change 2197 ≤ x; omega), (by change x ≤ 2208; omega)⟩
            · exact ⟨34, (by change 2209 ≤ x; omega), (by change x ≤ 2400; omega)⟩
        · by_cases h37 : x < 3125
          · by_cases h36 : x < 2809
            · exact ⟨35, (by change 2401 ≤ x; omega), (by change x ≤ 2808; omega)⟩
            · exact ⟨36, (by change 2809 ≤ x; omega), (by change x ≤ 3124; omega)⟩
          · by_cases h38 : x < 3481
            · exact ⟨37, (by change 3125 ≤ x; omega), (by change x ≤ 3480; omega)⟩
            · exact ⟨38, (by change 3481 ≤ x; omega), (by change x ≤ 3720; omega)⟩
    · by_cases h45 : x < 6241
      · by_cases h42 : x < 4913
        · by_cases h40 : x < 4096
          · exact ⟨39, (by change 3721 ≤ x; omega), (by change x ≤ 4095; omega)⟩
          · by_cases h41 : x < 4489
            · exact ⟨40, (by change 4096 ≤ x; omega), (by change x ≤ 4488; omega)⟩
            · exact ⟨41, (by change 4489 ≤ x; omega), (by change x ≤ 4912; omega)⟩
        · by_cases h43 : x < 5041
          · exact ⟨42, (by change 4913 ≤ x; omega), (by change x ≤ 5040; omega)⟩
          · by_cases h44 : x < 5329
            · exact ⟨43, (by change 5041 ≤ x; omega), (by change x ≤ 5328; omega)⟩
            · exact ⟨44, (by change 5329 ≤ x; omega), (by change x ≤ 6240; omega)⟩
      · by_cases h48 : x < 6889
        · by_cases h46 : x < 6561
          · exact ⟨45, (by change 6241 ≤ x; omega), (by change x ≤ 6560; omega)⟩
          · by_cases h47 : x < 6859
            · exact ⟨46, (by change 6561 ≤ x; omega), (by change x ≤ 6858; omega)⟩
            · exact ⟨47, (by change 6859 ≤ x; omega), (by change x ≤ 6888; omega)⟩
        · by_cases h50 : x < 8192
          · by_cases h49 : x < 7921
            · exact ⟨48, (by change 6889 ≤ x; omega), (by change x ≤ 7920; omega)⟩
            · exact ⟨49, (by change 7921 ≤ x; omega), (by change x ≤ 8191; omega)⟩
          · by_cases h51 : x < 9409
            · exact ⟨50, (by change 8192 ≤ x; omega), (by change x ≤ 9408; omega)⟩
            · exact ⟨51, (by change 9409 ≤ x; omega), (by change x ≤ 10000; omega)⟩

private theorem limits (x : ℕ) (hx : 2 ≤ x) (hX : x ≤ 10000) :
    (cor x).den ≤ 90090 ∧ ((cor x).den = 90090 ↔ 8192 ≤ x ∧ x ≤ 9408) := by
  obtain ⟨i, h1, h2⟩ := cover x hx hX
  have eq : cor x = val i :=
    le_antisymm ((mono h2).trans_eq (extrema i).2) ((extrema i).1 ▸ mono h1)
  rw [eq];
  have tab :
    ∀ i : Fin 52,
      (val i).den ≤ 90090 ∧
        ((val i).den = 90090 ↔ lo i = 8192) ∧
          (lo i = 8192 → hi i = 9408) ∧ (lo i ≠ 8192 → hi i < 8192 ∨ 9408 < lo i) :=
    by decide +kernel
  obtain ⟨le, h, hhi, hno⟩ := tab i; refine ⟨le, h.trans ?_⟩; constructor
  · intro e; exact ⟨e ▸ h1, hhi e ▸ h2⟩
  · intro ⟨l, r⟩; by_contra ne; rcases hno ne with e | e <;> omega

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 10000) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 101, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 101 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 10000 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private def primes (x : ℕ) :=
  (List.range (x + 1)).filter testPrime

private theorem cnt (x : ℕ) : (primes x).length = x.primeCounting := by
  have eq : (primes x).toFinset = x.primesLE := by
    ext p
    simp [primes, Nat.mem_primesLE, test_spec]
  rw [← Nat.primesLE_card_eq_primeCounting, ← eq];
  exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm

private def piSamples : Fin 5 → ℕ :=
  ![10, 100, 1000, 5000, 10000]

private def piVal : Fin 5 → ℕ :=
  ![4, 25, 168, 669, 1229]

private def weights : Fin 5 → ℚ :=
  ![16 / 3, 428 / 15, 445273 / 2520, 18948359 / 27720, 56175529 / 45045]

private theorem numval (i : Fin 5) :
    J (piSamples i).log2 (fun j ↦ (pk (piSamples i) j : ℚ)) 1 = weights i := by
  have le : ∀ i : Fin 5, 2 ≤ piSamples i ∧ piSamples i ≤ 10000 := by decide
  rw [separate _ (le i).1 (le i).2, ← cnt];
  have hpi : ∀ j : Fin 5, (primes (piSamples j)).length = piVal j := by decide +kernel
  rw [hpi];
  exact (by decide +kernel : ∀ j : Fin 5, (piVal j : ℚ) + cor (piSamples j) = weights j) i

/-- **The largest reduced denominator of the prime-power count through ten thousand**

For $2\le X\le10000$ let $K=\lfloor\log_2 X\rfloor$ and $P_k(X)=\#\{p:p^k\le X\}$,
where $p$ runs over primes. Put $J_j(X)=\sum_{k=1}^{\lfloor K/j\rfloor} P_{jk}(X)/k$.
Then $\pi(X)=\sum_{j=1}^{K}\mu(j)J_j(X)/j$. At $X=10,100,1000,5000,10000$ the
values of $J_1$ are $16/3,428/15,445273/2520,18948359/27720,56175529/45045$.
Over these integer endpoints from 2 through 10000, its largest reduced denominator is
90090. It occurs precisely for $8192\le X\le9408$. Only proper prime powers can change
the denominator; there are 51 such powers up to 10000, and $97^2=9409$ ends the plateau.

Source: Don Zagier, [The First 50 Million Prime Numbers](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF03039306/fulltext.pdf#page=4),
printed p. 10 and Remark (7), p. 17. The count uses the exact prime-power weights, not
an approximation to the prime counting function. -/
public theorem largest_denominator_of_the_prime_power_count_through_ten_thousand :
    let P (x k : ℕ) := (x.primesLE.filter fun p ↦ p ^ k ≤ x).card
    let J (x j : ℕ) := ∑ i ∈ range (x.log2 / j), (P x (j * (i + 1)) : ℚ) / (i + 1 : ℕ)
    let xs : Fin 5 → ℕ := ![10, 100, 1000, 5000, 10000]
    (∀ x : ℕ,
        2 ≤ x →
          x ≤ 10000 →
            (∑ j ∈ range x.log2,
                  (ArithmeticFunction.moebius (j + 1) : ℚ) * J x (j + 1) / (j + 1 : ℕ)) =
                x.primeCounting ∧
              (J x 1).den ≤ 90090 ∧ ((J x 1).den = 90090 ↔ 8192 ≤ x ∧ x ≤ 9408)) ∧
      (∀ i : Fin 5,
          J (xs i) 1 =
            ![16 / 3, 428 / 15, 445273 / 2520, 18948359 / 27720, 56175529 / 45045] i) ∧
        ((((100 : ℕ).primesLE ×ˢ Icc 2 13).filter (fun v ↦ v.1 ^ v.2 ≤ 10000)).image
              (fun v ↦ v.1 ^ v.2)).card =
          51 := by
  intro p j xs; constructor
  · intro x h u
    have b := logbounds x h u
    let f (k : ℕ) : ℚ := pk x k
    have e : inverse x.log2 f = (x.primeCounting : ℚ) :=
      (inv x.log2 b.1 b.2 f).trans (congrArg (fun n : ℕ ↦ (n : ℚ)) (first x))
    have de : (j x 1).den = (cor x).den :=
      (congrArg Rat.den (separate x h u)).trans (Rat.natCast_add_den _ _)
    exact ⟨e, de ▸ (limits x h u)⟩
  · refine ⟨numval, ?_⟩; rw [← small_eq]; decide +kernel

end MetaMathlibExt
