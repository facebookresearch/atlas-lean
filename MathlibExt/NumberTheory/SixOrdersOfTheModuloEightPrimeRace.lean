/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.ResidueClass
import Mathlib

/-! # Endpoint counts for the four prime classes modulo eight -/

namespace MetaMathlibExt

open Finset

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 5000) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 71, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 71 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 5000 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private abbrev score (n a : ℕ) :=
  Nat.primeCountingMod n 8 a

private def inc (n a : ℕ) : ℕ :=
  if testPrime n && (n % 8 == a % 8) then 1 else 0

private theorem next (n a : ℕ) : score (n + 1) a = score n a + inc (n + 1) a := by
  have hi : inc (n + 1) a = (if (n + 1).Prime ∧ n + 1 ≡ a [MOD 8] then 1 else 0) := by
    unfold inc
    by_cases h : (n + 1).Prime ∧ (n + 1) % 8 = a % 8 <;>
      simp [Bool.and_eq_true, test_spec, Nat.ModEq, h]
  simp only [score, Nat.primeCountingMod_eq_card_filter_range,
    ← Nat.count_eq_card_filter_range, hi]
  exact Nat.count_succ _ _

private abbrev Row :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private local instance rowDecidableEq : DecidableEq Row :=
  (@instDecidableEqProd _ _ Nat.decEq
    (@instDecidableEqProd _ _ Nat.decEq
      (@instDecidableEqProd _ _ Nat.decEq
        (@instDecidableEqProd _ _ Nat.decEq
          (@instDecidableEqProd _ _ Nat.decEq
            (@instDecidableEqProd _ _ Nat.decEq
              (@instDecidableEqProd _ _ Nat.decEq
                (@instDecidableEqProd _ _ Nat.decEq
                  (@instDecidableEqProd _ _ Nat.decEq
                    (@instDecidableEqProd _ _ Nat.decEq
                      (@instDecidableEqProd _ _ Nat.decEq
                        (@instDecidableEqProd _ _ Nat.decEq Nat.decEq))))))))))))

private def incHist (j x a b c d : ℕ) : Bool :=
  match j with
  | 0 => decide (b > c ∧ c > d)
  | 1 => decide (b > d ∧ d > c)
  | 2 => decide (c > b ∧ b > d)
  | 3 => decide (c > d ∧ d > b)
  | 4 => decide (d > b ∧ b > c)
  | 5 => decide (d > c ∧ c > b)
  | 6 => decide (b = c ∧ c = d)
  | 7 => decide ((b = c ∨ b = d ∨ c = d) ∧ ¬(b = c ∧ c = d))
  | _ => decide (23 ≤ x ∧ ¬(a < b ∧ a < c ∧ a < d))

private def days (j n : ℕ) : ℕ :=
  Nat.count
    (fun x ↦ 0 < x ∧ incHist j x (score x 1) (score x 3) (score x 5) (score x 7) = true)
    (n + 1)

private def data (n : ℕ) : Row :=
  (score n 1, score n 3, score n 5, score n 7, days 0 n, days 1 n, days 2 n, days 3 n,
    days 4 n, days 5 n, days 6 n, days 7 n, days 8 n)

private def step (x : ℕ) (s : Row) : Row :=
  let a := s.1 + inc x 1
  let b := s.2.1 + inc x 3
  let c := s.2.2.1 + inc x 5
  let d := s.2.2.2.1 + inc x 7
  let f (j n : ℕ) := n + (if incHist j x a b c d then 1 else 0)
  (a, b, c, d, f 0 s.2.2.2.2.1, f 1 s.2.2.2.2.2.1, f 2 s.2.2.2.2.2.2.1, f 3 s.2.2.2.2.2.2.2.1,
    f 4 s.2.2.2.2.2.2.2.2.1, f 5 s.2.2.2.2.2.2.2.2.2.1, f 6 s.2.2.2.2.2.2.2.2.2.2.1,
    f 7 s.2.2.2.2.2.2.2.2.2.2.2.1, f 8 s.2.2.2.2.2.2.2.2.2.2.2.2)

private theorem step_data (n : ℕ) : step (n + 1) (data n) = data (n + 1) := by
  simp only [step, data, days, ← next, Nat.count_succ _ (n + 1), Nat.zero_lt_succ, true_and]

private def scan : ℕ → ℕ → Row → Row
  | 0, _, s => s
  | k + 1, x, s => scan k (x + 1) (step (x + 1) s)

private theorem scan_data (k x : ℕ) : scan k x (data x) = data (x + k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [scan, step_data, ih]; congr 1; omega

private def verify (x : ℕ) (s : Row) : List (ℕ × Row) → Bool
  | [] => true
  | (y, t) :: rest => decide (x ≤ y) && decide (scan (y - x) x s = t) && verify y t rest

private theorem verify_sound (xs : List (ℕ × Row)) (x : ℕ) (s : Row) (h : data x = s)
    (hv : verify x s xs = true) : ∀ z ∈ xs, data z.1 = z.2 := by
  induction xs generalizing x s with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨y, t⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    have eq : data y = t := by
      have H := scan_data (y - x) x
      rw [show x + (y - x) = y by omega, h] at H
      exact H.symm.trans hv.1.2
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact eq
    · exact ih y t eq hv.2 w hw

private theorem atZero : data 0 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) := by decide +kernel

private def samples22 : List (ℕ × Row) :=
  [(22, (1, 3, 2, 1, 4, 0, 0, 0, 0, 0, 6, 12, 0))]

private theorem at22 : data 22 = (1, 3, 2, 1, 4, 0, 0, 0, 0, 0, 6, 12, 0) := by
  have h : verify 0 (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) samples22 = true := by
    decide +kernel
  exact verify_sound _ _ _ atZero h (22, _) (by decide +kernel)

private def samples23 : List (ℕ × Row) :=
  [(23, (1, 3, 2, 2, 4, 0, 0, 0, 0, 0, 6, 13, 0))]

private theorem at23 : data 23 = (1, 3, 2, 2, 4, 0, 0, 0, 0, 0, 6, 13, 0) := by
  have h : verify 22 (1, 3, 2, 1, 4, 0, 0, 0, 0, 0, 6, 12, 0) samples23 = true := by
    decide +kernel
  exact verify_sound _ _ _ at22 h (23, _) (by decide +kernel)

private def samples1000 : List (ℕ × Row) :=
  [(87, (3, 7, 6, 6, 4, 0, 6, 0, 0, 0, 22, 55, 0)),
    (151, (7, 10, 9, 9, 6, 0, 6, 0, 0, 0, 30, 109, 0)),
    (215, (8, 13, 13, 12, 12, 0, 8, 0, 0, 0, 30, 165, 0)),
    (279, (11, 15, 16, 16, 12, 0, 8, 0, 0, 0, 48, 211, 0)),
    (343, (14, 18, 18, 17, 12, 0, 8, 0, 0, 0, 64, 259, 0)),
    (407, (16, 20, 22, 20, 14, 0, 8, 0, 0, 0, 76, 309, 0)),
    (471, (20, 23, 24, 23, 14, 0, 20, 8, 0, 0, 76, 353, 0)),
    (535, (21, 26, 25, 26, 14, 0, 20, 8, 6, 4, 76, 407, 0)),
    (599, (24, 30, 27, 27, 50, 0, 20, 8, 6, 4, 82, 429, 0)),
    (663, (27, 33, 30, 30, 50, 36, 20, 8, 6, 4, 82, 457, 0)),
    (727, (28, 35, 33, 32, 101, 36, 20, 8, 6, 4, 82, 470, 0)),
    (791, (30, 37, 36, 34, 145, 36, 20, 8, 6, 4, 82, 490, 0)),
    (855, (31, 39, 40, 36, 162, 36, 23, 8, 6, 4, 82, 534, 0)),
    (919, (33, 42, 41, 40, 175, 36, 32, 8, 6, 4, 82, 576, 0)),
    (983, (37, 44, 42, 42, 232, 36, 32, 8, 6, 4, 82, 583, 0)),
    (1000, (37, 44, 43, 43, 232, 42, 32, 8, 6, 4, 82, 594, 0))]

private theorem at1000 : data 1000 = (37, 44, 43, 43, 232, 42, 32, 8, 6, 4, 82, 594, 0) := by
  have h : verify 23 (1, 3, 2, 2, 4, 0, 0, 0, 0, 0, 6, 13, 0) samples1000 = true := by
    decide +kernel
  exact verify_sound _ _ _ at23 h (1000, _) (by decide +kernel)

private def samples1024 : List (ℕ × Row) :=
  [(1024, (38, 45, 45, 43, 234, 42, 32, 8, 6, 4, 82, 616, 0))]

private theorem at1024 : data 1024 = (38, 45, 45, 43, 234, 42, 32, 8, 6, 4, 82, 616, 0) := by
  have h :
    verify 1000 (37, 44, 43, 43, 232, 42, 32, 8, 6, 4, 82, 594, 0) samples1024 = true := by
    decide +kernel
  exact verify_sound _ _ _ at1000 h (1024, _) (by decide +kernel)

private def samples2000 : List (ℕ × Row) :=
  [(1088, (40, 46, 47, 47, 234, 42, 32, 8, 6, 4, 100, 662, 0)),
    (1152, (42, 48, 50, 49, 234, 42, 32, 24, 6, 4, 102, 708, 0)),
    (1216, (45, 51, 52, 49, 234, 42, 42, 34, 6, 4, 102, 752, 0)),
    (1280, (47, 52, 55, 52, 234, 42, 76, 34, 6, 4, 102, 782, 0)),
    (1344, (50, 55, 56, 55, 234, 42, 120, 34, 6, 4, 102, 802, 0)),
    (1408, (51, 55, 58, 57, 234, 42, 120, 70, 6, 4, 102, 830, 0)),
    (1472, (53, 58, 60, 61, 234, 42, 120, 94, 6, 12, 102, 862, 0)),
    (1536, (55, 62, 61, 63, 234, 42, 120, 94, 12, 62, 102, 870, 0)),
    (1600, (56, 64, 63, 67, 234, 42, 120, 94, 54, 62, 102, 892, 0)),
    (1664, (59, 66, 66, 69, 234, 42, 120, 94, 78, 62, 102, 932, 0)),
    (1728, (61, 69, 69, 69, 234, 42, 120, 94, 80, 68, 108, 982, 0)),
    (1792, (63, 71, 72, 71, 234, 42, 132, 94, 80, 68, 114, 1028, 0)),
    (1856, (64, 72, 72, 74, 234, 42, 132, 94, 80, 68, 122, 1084, 0)),
    (1920, (67, 74, 75, 76, 234, 42, 132, 94, 80, 118, 122, 1098, 0)),
    (1984, (67, 76, 78, 77, 234, 42, 132, 108, 80, 128, 122, 1138, 0)),
    (2000, (68, 77, 79, 78, 234, 42, 132, 112, 80, 128, 122, 1150, 0))]

private theorem at2000 :
    data 2000 = (68, 77, 79, 78, 234, 42, 132, 112, 80, 128, 122, 1150, 0) := by
  have h :
    verify 1024 (38, 45, 45, 43, 234, 42, 32, 8, 6, 4, 82, 616, 0) samples2000 = true := by
    decide +kernel
  exact verify_sound _ _ _ at1024 h (2000, _) (by decide +kernel)

private def samples2048 : List (ℕ × Row) :=
  [(2048, (69, 80, 80, 79, 236, 42, 132, 114, 80, 128, 122, 1194, 0))]

private theorem at2048 :
    data 2048 = (69, 80, 80, 79, 236, 42, 132, 114, 80, 128, 122, 1194, 0) := by
  have h :
    verify 2000 (68, 77, 79, 78, 234, 42, 132, 112, 80, 128, 122, 1150, 0) samples2048 =
      true :=
    by decide +kernel
  exact verify_sound _ _ _ at2000 h (2048, _) (by decide +kernel)

private def samples3072 : List (ℕ × Row) :=
  [(2112, (71, 82, 82, 82, 236, 42, 146, 114, 80, 128, 124, 1242, 0)),
    (2176, (76, 83, 83, 83, 236, 42, 146, 114, 80, 128, 176, 1254, 0)),
    (2240, (76, 85, 86, 85, 236, 48, 148, 114, 80, 128, 178, 1308, 0)),
    (2304, (79, 88, 88, 86, 278, 48, 148, 114, 80, 128, 178, 1330, 0)),
    (2368, (79, 90, 92, 88, 278, 48, 208, 114, 80, 128, 178, 1334, 0)),
    (2432, (82, 92, 94, 91, 278, 48, 272, 114, 80, 128, 178, 1334, 0)),
    (2496, (84, 94, 96, 92, 278, 48, 324, 114, 80, 128, 178, 1346, 0)),
    (2560, (85, 96, 98, 95, 278, 48, 378, 114, 80, 128, 178, 1356, 0)),
    (2624, (88, 97, 99, 96, 278, 48, 442, 114, 80, 128, 178, 1356, 0)),
    (2688, (90, 99, 100, 100, 278, 48, 468, 120, 80, 128, 178, 1388, 0)),
    (2752, (93, 102, 103, 102, 278, 48, 468, 126, 80, 128, 194, 1430, 0)),
    (2816, (96, 103, 105, 104, 278, 48, 468, 148, 80, 128, 194, 1472, 0)),
    (2880, (98, 106, 107, 105, 278, 48, 496, 150, 80, 128, 194, 1506, 0)),
    (2944, (99, 107, 109, 108, 278, 48, 502, 186, 80, 128, 194, 1528, 0)),
    (3008, (102, 109, 110, 109, 278, 48, 530, 204, 80, 128, 194, 1546, 0)),
    (3072, (104, 112, 112, 110, 282, 48, 536, 204, 80, 128, 194, 1600, 0))]

private theorem at3072 :
    data 3072 = (104, 112, 112, 110, 282, 48, 536, 204, 80, 128, 194, 1600, 0) := by
  have h :
    verify 2048 (69, 80, 80, 79, 236, 42, 132, 114, 80, 128, 122, 1194, 0) samples3072 =
      true :=
    by decide +kernel
  exact verify_sound _ _ _ at2048 h (3072, _) (by decide +kernel)

private def samples4096 : List (ℕ × Row) :=
  [(3136, (106, 113, 113, 112, 308, 48, 536, 204, 80, 128, 194, 1638, 0)),
    (3200, (108, 115, 114, 114, 316, 48, 536, 204, 80, 128, 194, 1694, 0)),
    (3264, (111, 118, 117, 114, 332, 48, 536, 204, 80, 128, 194, 1742, 0)),
    (3328, (112, 121, 118, 116, 396, 48, 536, 204, 80, 128, 194, 1742, 0)),
    (3392, (114, 124, 120, 119, 446, 48, 536, 204, 80, 128, 194, 1756, 0)),
    (3456, (116, 124, 121, 120, 504, 48, 536, 204, 80, 128, 194, 1762, 0)),
    (3520, (117, 127, 124, 122, 568, 48, 536, 204, 80, 128, 194, 1762, 0)),
    (3584, (118, 130, 128, 125, 632, 48, 536, 204, 80, 128, 194, 1762, 0)),
    (3648, (120, 131, 130, 128, 690, 48, 536, 204, 80, 128, 194, 1768, 0)),
    (3712, (122, 133, 133, 129, 750, 48, 536, 204, 80, 128, 194, 1772, 0)),
    (3776, (124, 134, 134, 132, 750, 48, 542, 204, 80, 128, 194, 1830, 0)),
    (3840, (126, 136, 136, 133, 786, 48, 542, 204, 80, 128, 194, 1858, 0)),
    (3904, (128, 137, 138, 135, 788, 48, 570, 204, 80, 128, 194, 1892, 0)),
    (3968, (129, 141, 139, 139, 824, 48, 578, 204, 80, 128, 194, 1912, 0)),
    (4032, (130, 144, 142, 140, 862, 48, 578, 204, 80, 128, 194, 1938, 0)),
    (4096, (133, 146, 143, 141, 926, 48, 578, 204, 80, 128, 194, 1938, 0))]

private theorem at4096 :
    data 4096 = (133, 146, 143, 141, 926, 48, 578, 204, 80, 128, 194, 1938, 0) := by
  have h :
    verify 3072 (104, 112, 112, 110, 282, 48, 536, 204, 80, 128, 194, 1600, 0) samples4096 =
      true :=
    by decide +kernel
  exact verify_sound _ _ _ at3072 h (4096, _) (by decide +kernel)

private def samples5000 : List (ℕ × Row) :=
  [(4160, (135, 148, 145, 144, 984, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4224, (138, 150, 145, 144, 1048, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4288, (140, 153, 148, 146, 1112, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4352, (143, 154, 149, 147, 1176, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4416, (144, 155, 152, 148, 1240, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4480, (146, 156, 153, 151, 1304, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4544, (148, 159, 155, 152, 1368, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4608, (149, 161, 157, 155, 1432, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4672, (151, 163, 159, 157, 1496, 48, 578, 204, 80, 128, 194, 1944, 0)),
    (4736, (154, 165, 160, 159, 1530, 48, 578, 204, 80, 128, 194, 1974, 0)),
    (4800, (155, 166, 161, 163, 1544, 90, 578, 204, 80, 128, 194, 1982, 0)),
    (4864, (157, 166, 163, 164, 1544, 154, 578, 204, 80, 128, 194, 1982, 0)),
    (4928, (158, 166, 165, 167, 1544, 192, 578, 204, 90, 128, 194, 1998, 0)),
    (4992, (160, 168, 168, 170, 1544, 192, 578, 204, 106, 142, 194, 2032, 0)),
    (5000, (161, 168, 168, 171, 1544, 192, 578, 204, 106, 142, 194, 2040, 0))]

private theorem at5000 :
    data 5000 = (161, 168, 168, 171, 1544, 192, 578, 204, 106, 142, 194, 2040, 0) := by
  have h :
    verify 4096 (133, 146, 143, 141, 926, 48, 578, 204, 80, 128, 194, 1938, 0) samples5000 =
      true :=
    by decide +kernel
  exact verify_sound _ _ _ at4096 h (5000, _) (by decide +kernel)

private theorem scores {n : ℕ} {s : Row} (h : data n = s) :
    (score n 1, score n 3, score n 5, score n 7) = (s.1, s.2.1, s.2.2.1, s.2.2.2.1) :=
  congrArg (fun z : Row ↦ (z.1, z.2.1, z.2.2.1, z.2.2.2.1)) h

private theorem total0 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧ (score x 3 > score x 5 ∧ score x 5 > score x 7)).card =
      s.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total1 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧ (score x 3 > score x 7 ∧ score x 7 > score x 5)).card =
      s.2.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total2 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧ (score x 5 > score x 3 ∧ score x 3 > score x 7)).card =
      s.2.2.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total3 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧ (score x 5 > score x 7 ∧ score x 7 > score x 3)).card =
      s.2.2.2.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total4 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧ (score x 7 > score x 3 ∧ score x 3 > score x 5)).card =
      s.2.2.2.2.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total5 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧ (score x 7 > score x 5 ∧ score x 5 > score x 3)).card =
      s.2.2.2.2.2.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total6 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧ (score x 3 = score x 5 ∧ score x 5 = score x 7)).card =
      s.2.2.2.2.2.2.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total7 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧
            ((score x 3 = score x 5 ∨ score x 3 = score x 7 ∨ score x 5 = score x 7) ∧
              ¬(score x 3 = score x 5 ∧ score x 5 = score x 7))).card =
      s.2.2.2.2.2.2.2.2.2.2.2.1 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem total8 {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦
          0 < x ∧
            (23 ≤ x ∧
              ¬(score x 1 < score x 3 ∧
                  score x 1 < score x 5 ∧ score x 1 < score x 7))).card =
      s.2.2.2.2.2.2.2.2.2.2.2.2 := by
  subst s
  simp only [data, days, Nat.count_eq_card_filter_range, incHist, decide_eq_true_eq]

private theorem pack (a b c d e f : ℕ) (ha : a = 1544) (hb : b = 192) (hc : c = 578)
    (hd : d = 204) (he : e = 106) (hf : f = 142) :
    (a, b, c, d, e, f) = (1544, 192, 578, 204, 106, 142) := by simp [*]

/-- **Six strict orders of the modulo-eight prime counts through 5000**

For each integer $1≤x≤5000$ compare the numbers of primes through $x$ in classes 3, 5 and 7.
In descending class orders $357,375,537,573,735,753$ the endpoint counts are respectively
$1544,192,578,204,106,142$. There are 194 triple ties and 2040 ties of exactly two scores.
Class 1 is strictly behind all three classes at every integer from 23 through 5000.
These are unweighted counts of integer endpoints on this finite interval.

Source: Andrew Granville and Greg Martin, [Prime number races](https://arxiv.org/pdf/math/0408319#page=20),
Table 7 on p. 20 and the order comparisons on pp. 26–27. The exact finite histogram is
computed here, not inferred from a limiting distribution. -/
public theorem six_orders_of_the_modulo_eight_prime_race :
    let c (x j : ℕ) := Nat.primeCountingMod x 8 j
    let days (P : ℕ → Prop) [DecidablePred P] :=
      ((range 5001).filter fun x ↦ 0 < x ∧ P x).card
    let strict (a b d : ℕ) := days (fun x ↦ c x a > c x b ∧ c x b > c x d)
    (strict 3 5 7, strict 3 7 5, strict 5 3 7, strict 5 7 3, strict 7 3 5, strict 7 5 3) =
        (1544, 192, 578, 204, 106, 142) ∧
      days (fun x ↦ c x 3 = c x 5 ∧ c x 5 = c x 7) = 194 ∧
        days
              (fun x ↦
                (c x 3 = c x 5 ∨ c x 3 = c x 7 ∨ c x 5 = c x 7) ∧
                  ¬(c x 3 = c x 5 ∧ c x 5 = c x 7)) =
            2040 ∧
          (∀ x, 23 ≤ x → x ≤ 5000 → c x 1 < c x 3 ∧ c x 1 < c x 5 ∧ c x 1 < c x 7) ∧
            c 22 1 = 1 ∧
              c 22 7 = 1 ∧ (c 5000 1, c 5000 3, c 5000 5, c 5000 7) = (161, 168, 168, 171) := by
  intro c days' strict
  have E0 : days' (fun x ↦ c x 3 > c x 5 ∧ c x 5 > c x 7) = 1544 := total0 at5000
  have E1 : days' (fun x ↦ c x 3 > c x 7 ∧ c x 7 > c x 5) = 192 := total1 at5000
  have E2 : days' (fun x ↦ c x 5 > c x 3 ∧ c x 3 > c x 7) = 578 := total2 at5000
  have E3 : days' (fun x ↦ c x 5 > c x 7 ∧ c x 7 > c x 3) = 204 := total3 at5000
  have E4 : days' (fun x ↦ c x 7 > c x 3 ∧ c x 3 > c x 5) = 106 := total4 at5000
  have E5 : days' (fun x ↦ c x 7 > c x 5 ∧ c x 5 > c x 3) = 142 := total5 at5000
  have E6 : days' (fun x ↦ c x 3 = c x 5 ∧ c x 5 = c x 7) = 194 := total6 at5000
  have E7 :
    days'
        (fun x ↦
          (c x 3 = c x 5 ∨ c x 3 = c x 7 ∨ c x 5 = c x 7) ∧
            ¬(c x 3 = c x 5 ∧ c x 5 = c x 7)) =
      2040 :=
    total7 at5000
  have E8 : days' (fun x ↦ 23 ≤ x ∧ ¬(c x 1 < c x 3 ∧ c x 1 < c x 5 ∧ c x 1 < c x 7)) = 0 :=
    total8 at5000
  have last (x : ℕ) (hx : 23 ≤ x) (hy : x ≤ 5000) :
    c x 1 < c x 3 ∧ c x 1 < c x 5 ∧ c x 1 < c x 7 := by
    by_contra h
    have mem :
      x ∈
        (range 5001).filter
          (fun x ↦ 0 < x ∧ 23 ≤ x ∧ ¬(c x 1 < c x 3 ∧ c x 1 < c x 5 ∧ c x 1 < c x 7)) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hx, h⟩
    exact (nonempty_iff_ne_empty.mp ⟨x, mem⟩) (card_eq_zero.mp E8)
  refine
    ⟨?_, E6, E7, last, (Prod.mk.inj (scores at22)).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (scores at22)).2).2).2, scores at5000⟩
  exact
    pack (strict 3 5 7) (strict 3 7 5) (strict 5 3 7) (strict 5 7 3) (strict 7 3 5)
      (strict 7 5 3) E0 E1 E2 E3 E4 E5

end MetaMathlibExt
