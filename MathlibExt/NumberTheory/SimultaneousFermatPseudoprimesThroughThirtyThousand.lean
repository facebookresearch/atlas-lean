/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Two-base pseudoprimes in a finite interval -/

namespace MetaMathlibExt
open Finset
private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 30000) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 174, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 174 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 30000 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private def composite (n : ℕ) :=
  decide (2 < n) && (n % 2 == 1) && !testPrime n

private def congr (b n : ℕ) :=
  Nat.powMod b n n == b % n

private def pass (b n : ℕ) :=
  composite n && congr b n

private def both (n : ℕ) :=
  pass 2 n && pass 3 n

private def car (n : ℕ) :=
  pass 2 n && decide (n.primeFactorsList.Nodup ∧ ∀ p ∈ n.primeFactorsList, p - 1 ∣ n - 1)

private theorem pass_spec (b n : ℕ) :
    pass b n = true ↔ 2 < n ∧ n % 2 = 1 ∧ ¬n.Prime ∧ b ^ n ≡ b [MOD n] := by
  simp [pass, composite, congr, Nat.powMod_def, Nat.ModEq, ← Bool.not_eq_true, test_spec,
    and_assoc]

private theorem car_spec (n : ℕ) : car n = true ↔ n.IsCarmichael := by
  simp only [car, Bool.and_eq_true, decide_eq_true_eq, pass_spec]
  constructor
  · rintro ⟨⟨hn, _, np, _⟩, sq, ds⟩;
    exact Nat.isCarmichael_iff_korselt_primeFactorsList.mpr ⟨hn, np, sq, ds⟩
  · intro h; have hs := Nat.isCarmichael_iff_korselt_primeFactorsList.mp h
    have c := h.probablePrime_of_coprime (Nat.coprime_two_left.mpr h.odd)
    have e := ((Nat.probablePrime_iff_modEq n (by decide : 1 ≤ 2)).mp c).mul_right 2
    rw [← pow_succ, Nat.sub_add_cancel (by have := h.two_lt; omega), one_mul] at e
    exact ⟨⟨h.two_lt, Nat.odd_iff.mp h.odd, h.not_prime, e⟩, hs.2.2⟩

private abbrev Row :=
  ℕ × ℕ × ℕ × ℕ

private def data (n : ℕ) : Row :=
  (Nat.count (fun i ↦ pass 2 i = true) (n + 1), Nat.count (fun i ↦ pass 3 i = true) (n + 1),
    Nat.count (fun i ↦ both i = true) (n + 1), Nat.count (fun i ↦ car i = true) (n + 1))

private def step (n : ℕ) (r : Row) : Row :=
  let p := pass 2 n;
  let q := pass 3 n
  (r.1 + (if p then 1 else 0), r.2.1 + (if q then 1 else 0),
    r.2.2.1 + (if p && q then 1 else 0), r.2.2.2 + (if car n then 1 else 0))

private theorem step_data (n : ℕ) : step (n + 1) (data n) = data (n + 1) := by
  unfold step data
  rw [Nat.count_succ (fun i ↦ pass 2 i = true) (n + 1),
    Nat.count_succ (fun i ↦ pass 3 i = true) (n + 1),
    Nat.count_succ (fun i ↦ both i = true) (n + 1),
    Nat.count_succ (fun i ↦ car i = true) (n + 1)]
  rfl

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

private theorem atZero : data 0 = (0, 0, 0, 0) := by decide +kernel

private def samples1000 : List (ℕ × Row) :=
  [(96, (0, 1, 0, 0)), (192, (0, 2, 0, 0)), (288, (0, 2, 0, 0)), (384, (1, 2, 0, 0)),
    (480, (1, 2, 0, 0)), (576, (2, 3, 1, 1)), (672, (3, 4, 1, 1)), (768, (3, 5, 1, 1)),
    (864, (3, 5, 1, 1)), (960, (3, 6, 1, 1)), (1000, (3, 6, 1, 1))]

private theorem at1000 : data 1000 = (3, 6, 1, 1) := by
  have h : verify 0 (0, 0, 0, 0) samples1000 = true := by decide +kernel
  exact verify_sound _ _ _ atZero h (1000, _) (by decide +kernel)

private def samples1920 : List (ℕ × Row) :=
  [(1096, (3, 6, 1, 1)), (1192, (4, 7, 2, 2)), (1288, (4, 7, 2, 2)), (1384, (4, 7, 2, 2)),
    (1480, (5, 7, 2, 2)), (1576, (5, 8, 2, 2)), (1672, (5, 8, 2, 2)), (1768, (6, 9, 3, 3)),
    (1864, (6, 9, 3, 3)), (1920, (7, 10, 3, 3))]

private theorem at1920 : data 1920 = (7, 10, 3, 3) := by
  have h : verify 1000 (3, 6, 1, 1) samples1920 = true := by decide +kernel
  exact verify_sound _ _ _ at1000 h (1920, _) (by decide +kernel)

private def samples3840 : List (ℕ × Row) :=
  [(2016, (7, 10, 3, 3)), (2112, (8, 10, 3, 3)), (2208, (8, 10, 3, 3)), (2304, (8, 10, 3, 3)),
    (2400, (8, 10, 3, 3)), (2496, (9, 11, 4, 4)), (2592, (9, 11, 4, 4)),
    (2688, (9, 12, 4, 4)), (2784, (10, 13, 5, 4)), (2880, (11, 14, 6, 5)),
    (2976, (11, 14, 6, 5)), (3072, (11, 14, 6, 5)), (3168, (11, 14, 6, 5)),
    (3264, (11, 14, 6, 5)), (3360, (12, 15, 6, 5)), (3456, (12, 16, 6, 5)),
    (3552, (12, 16, 6, 5)), (3648, (12, 16, 6, 5)), (3744, (12, 16, 6, 5)),
    (3840, (12, 17, 6, 5))]

private theorem at3840 : data 3840 = (12, 17, 6, 5) := by
  have h : verify 1920 (7, 10, 3, 3) samples3840 = true := by decide +kernel
  exact verify_sound _ _ _ at1920 h (3840, _) (by decide +kernel)

private def samples5000 : List (ℕ × Row) :=
  [(3936, (12, 17, 6, 5)), (4032, (12, 17, 6, 5)), (4128, (13, 17, 6, 5)),
    (4224, (13, 17, 6, 5)), (4320, (13, 17, 6, 5)), (4416, (15, 17, 6, 5)),
    (4512, (15, 17, 6, 5)), (4608, (15, 17, 6, 5)), (4704, (16, 17, 6, 5)),
    (4800, (16, 17, 6, 5)), (4896, (16, 17, 6, 5)), (4992, (16, 18, 6, 5)),
    (5000, (16, 18, 6, 5))]

private theorem at5000 : data 5000 = (16, 18, 6, 5) := by
  have h : verify 3840 (12, 17, 6, 5) samples5000 = true := by decide +kernel
  exact verify_sound _ _ _ at3840 h (5000, _) (by decide +kernel)

private def samples5760 : List (ℕ × Row) :=
  [(5096, (16, 18, 6, 5)), (5192, (16, 18, 6, 5)), (5288, (16, 18, 6, 5)),
    (5384, (16, 18, 6, 5)), (5480, (17, 18, 6, 5)), (5576, (17, 19, 6, 5)),
    (5672, (17, 19, 6, 5)), (5760, (17, 19, 6, 5))]

private theorem at5760 : data 5760 = (17, 19, 6, 5) := by
  have h : verify 5000 (16, 18, 6, 5) samples5760 = true := by decide +kernel
  exact verify_sound _ _ _ at5000 h (5760, _) (by decide +kernel)

private def samples7680 : List (ℕ × Row) :=
  [(5856, (17, 19, 6, 5)), (5952, (17, 19, 6, 5)), (6048, (17, 19, 6, 5)),
    (6144, (17, 19, 6, 5)), (6240, (17, 19, 6, 5)), (6336, (17, 19, 6, 5)),
    (6432, (17, 19, 6, 5)), (6528, (17, 19, 6, 5)), (6624, (18, 20, 7, 6)),
    (6720, (18, 20, 7, 6)), (6816, (18, 20, 7, 6)), (6912, (18, 20, 7, 6)),
    (7008, (18, 20, 7, 6)), (7104, (18, 20, 7, 6)), (7200, (18, 21, 7, 6)),
    (7296, (18, 21, 7, 6)), (7392, (18, 22, 7, 6)), (7488, (18, 22, 7, 6)),
    (7584, (18, 22, 7, 6)), (7680, (18, 22, 7, 6))]

private theorem at7680 : data 7680 = (18, 22, 7, 6) := by
  have h : verify 5760 (17, 19, 6, 5) samples7680 = true := by decide +kernel
  exact verify_sound _ _ _ at5760 h (7680, _) (by decide +kernel)

private def samples9600 : List (ℕ × Row) :=
  [(7776, (18, 22, 7, 6)), (7872, (18, 22, 7, 6)), (7968, (19, 22, 7, 6)),
    (8064, (19, 22, 7, 6)), (8160, (19, 22, 7, 6)), (8256, (19, 23, 7, 6)),
    (8352, (20, 23, 7, 6)), (8448, (20, 24, 7, 6)), (8544, (21, 24, 7, 6)),
    (8640, (21, 24, 7, 6)), (8736, (21, 24, 7, 6)), (8832, (21, 24, 7, 6)),
    (8928, (22, 25, 8, 7)), (9024, (22, 25, 8, 7)), (9120, (22, 25, 8, 7)),
    (9216, (22, 25, 8, 7)), (9312, (22, 25, 8, 7)), (9408, (22, 25, 8, 7)),
    (9504, (22, 25, 8, 7)), (9600, (22, 25, 8, 7))]

private theorem at9600 : data 9600 = (22, 25, 8, 7) := by
  have h : verify 7680 (18, 22, 7, 6) samples9600 = true := by decide +kernel
  exact verify_sound _ _ _ at7680 h (9600, _) (by decide +kernel)

private def samples10000 : List (ℕ × Row) :=
  [(9696, (22, 25, 8, 7)), (9792, (22, 25, 8, 7)), (9888, (22, 25, 8, 7)),
    (9984, (22, 25, 8, 7)), (10000, (22, 25, 8, 7))]

private theorem at10000 : data 10000 = (22, 25, 8, 7) := by
  have h : verify 9600 (22, 25, 8, 7) samples10000 = true := by decide +kernel
  exact verify_sound _ _ _ at9600 h (10000, _) (by decide +kernel)

private def samples11520 : List (ℕ × Row) :=
  [(10096, (22, 25, 8, 7)), (10192, (22, 25, 8, 7)), (10288, (23, 25, 8, 7)),
    (10384, (23, 25, 8, 7)), (10480, (23, 25, 8, 7)), (10576, (23, 25, 8, 7)),
    (10672, (24, 26, 9, 8)), (10768, (24, 26, 9, 8)), (10864, (24, 26, 9, 8)),
    (10960, (24, 26, 9, 8)), (11056, (24, 27, 9, 8)), (11152, (24, 27, 9, 8)),
    (11248, (24, 27, 9, 8)), (11344, (25, 27, 9, 8)), (11440, (25, 27, 9, 8)),
    (11520, (25, 27, 9, 8))]

private theorem at11520 : data 11520 = (25, 27, 9, 8) := by
  have h : verify 10000 (22, 25, 8, 7) samples11520 = true := by decide +kernel
  exact verify_sound _ _ _ at10000 h (11520, _) (by decide +kernel)

private def samples13440 : List (ℕ × Row) :=
  [(11616, (25, 27, 9, 8)), (11712, (25, 27, 9, 8)), (11808, (25, 27, 9, 8)),
    (11904, (25, 27, 9, 8)), (12000, (25, 27, 9, 8)), (12096, (25, 27, 9, 8)),
    (12192, (25, 27, 9, 8)), (12288, (25, 27, 9, 8)), (12384, (25, 27, 9, 8)),
    (12480, (25, 28, 9, 8)), (12576, (25, 28, 9, 8)), (12672, (25, 28, 9, 8)),
    (12768, (25, 28, 9, 8)), (12864, (26, 28, 9, 8)), (12960, (26, 28, 9, 8)),
    (13056, (26, 28, 9, 8)), (13152, (26, 28, 9, 8)), (13248, (26, 28, 9, 8)),
    (13344, (26, 28, 9, 8)), (13440, (26, 28, 9, 8))]

private theorem at13440 : data 13440 = (26, 28, 9, 8) := by
  have h : verify 11520 (25, 27, 9, 8) samples13440 = true := by decide +kernel
  exact verify_sound _ _ _ at11520 h (13440, _) (by decide +kernel)

private def samples15360 : List (ℕ × Row) :=
  [(13536, (26, 28, 9, 8)), (13632, (26, 28, 9, 8)), (13728, (26, 28, 9, 8)),
    (13824, (28, 28, 9, 8)), (13920, (28, 28, 9, 8)), (14016, (29, 28, 9, 8)),
    (14112, (29, 28, 9, 8)), (14208, (29, 28, 9, 8)), (14304, (29, 28, 9, 8)),
    (14400, (29, 29, 9, 8)), (14496, (30, 29, 9, 8)), (14592, (30, 29, 9, 8)),
    (14688, (30, 29, 9, 8)), (14784, (30, 29, 9, 8)), (14880, (30, 29, 9, 8)),
    (14976, (30, 29, 9, 8)), (15072, (30, 29, 9, 8)), (15168, (30, 29, 9, 8)),
    (15264, (30, 30, 9, 8)), (15360, (30, 30, 9, 8))]

private theorem at15360 : data 15360 = (30, 30, 9, 8) := by
  have h : verify 13440 (26, 28, 9, 8) samples15360 = true := by decide +kernel
  exact verify_sound _ _ _ at13440 h (15360, _) (by decide +kernel)

private def samples17280 : List (ℕ × Row) :=
  [(15456, (30, 30, 9, 8)), (15552, (30, 31, 9, 8)), (15648, (30, 31, 9, 8)),
    (15744, (31, 31, 9, 8)), (15840, (31, 31, 9, 8)), (15936, (32, 32, 10, 9)),
    (16032, (32, 32, 10, 9)), (16128, (32, 32, 10, 9)), (16224, (32, 32, 10, 9)),
    (16320, (32, 32, 10, 9)), (16416, (32, 32, 10, 9)), (16512, (32, 33, 10, 9)),
    (16608, (32, 34, 10, 9)), (16704, (32, 34, 10, 9)), (16800, (33, 34, 10, 9)),
    (16896, (33, 34, 10, 9)), (16992, (33, 34, 10, 9)), (17088, (33, 34, 10, 9)),
    (17184, (33, 34, 10, 9)), (17280, (33, 34, 10, 9))]

private theorem at17280 : data 17280 = (33, 34, 10, 9) := by
  have h : verify 15360 (30, 30, 9, 8) samples17280 = true := by decide +kernel
  exact verify_sound _ _ _ at15360 h (17280, _) (by decide +kernel)

private def samples19200 : List (ℕ × Row) :=
  [(17376, (33, 34, 10, 9)), (17472, (33, 34, 10, 9)), (17568, (33, 34, 10, 9)),
    (17664, (33, 34, 10, 9)), (17760, (33, 34, 10, 9)), (17856, (33, 34, 10, 9)),
    (17952, (33, 34, 10, 9)), (18048, (33, 34, 10, 9)), (18144, (33, 34, 10, 9)),
    (18240, (33, 34, 10, 9)), (18336, (33, 34, 10, 9)), (18432, (33, 34, 10, 9)),
    (18528, (33, 34, 10, 9)), (18624, (33, 34, 10, 9)), (18720, (34, 34, 10, 9)),
    (18816, (35, 35, 11, 9)), (18912, (35, 35, 11, 9)), (19008, (35, 35, 11, 9)),
    (19104, (35, 35, 11, 9)), (19200, (35, 35, 11, 9))]

private theorem at19200 : data 19200 = (35, 35, 11, 9) := by
  have h : verify 17280 (33, 34, 10, 9) samples19200 = true := by decide +kernel
  exact verify_sound _ _ _ at17280 h (19200, _) (by decide +kernel)

private def samples20000 : List (ℕ × Row) :=
  [(19296, (35, 35, 11, 9)), (19392, (35, 36, 11, 9)), (19488, (35, 36, 11, 9)),
    (19584, (35, 36, 11, 9)), (19680, (35, 36, 11, 9)), (19776, (35, 36, 11, 9)),
    (19872, (35, 36, 11, 9)), (19968, (36, 36, 11, 9)), (20000, (36, 36, 11, 9))]

private theorem at20000 : data 20000 = (36, 36, 11, 9) := by
  have h : verify 19200 (35, 35, 11, 9) samples20000 = true := by decide +kernel
  exact verify_sound _ _ _ at19200 h (20000, _) (by decide +kernel)

private def samples21120 : List (ℕ × Row) :=
  [(20096, (36, 36, 11, 9)), (20192, (36, 36, 11, 9)), (20288, (36, 36, 11, 9)),
    (20384, (36, 36, 11, 9)), (20480, (36, 36, 11, 9)), (20576, (36, 36, 11, 9)),
    (20672, (36, 36, 11, 9)), (20768, (36, 36, 11, 9)), (20864, (36, 36, 11, 9)),
    (20960, (36, 36, 11, 9)), (21056, (36, 36, 11, 9)), (21120, (36, 36, 11, 9))]

private theorem at21120 : data 21120 = (36, 36, 11, 9) := by
  have h : verify 20000 (36, 36, 11, 9) samples21120 = true := by decide +kernel
  exact verify_sound _ _ _ at20000 h (21120, _) (by decide +kernel)

private def samples23040 : List (ℕ × Row) :=
  [(21216, (36, 36, 11, 9)), (21312, (36, 36, 11, 9)), (21408, (36, 36, 11, 9)),
    (21504, (36, 36, 11, 9)), (21600, (36, 36, 11, 9)), (21696, (36, 36, 11, 9)),
    (21792, (36, 36, 11, 9)), (21888, (36, 36, 11, 9)), (21984, (36, 36, 11, 9)),
    (22080, (36, 36, 11, 9)), (22176, (36, 36, 11, 9)), (22272, (36, 36, 11, 9)),
    (22368, (36, 36, 11, 9)), (22464, (36, 36, 11, 9)), (22560, (36, 36, 11, 9)),
    (22656, (36, 36, 11, 9)), (22752, (36, 36, 11, 9)), (22848, (36, 36, 11, 9)),
    (22944, (36, 36, 11, 9)), (23040, (37, 36, 11, 9))]

private theorem at23040 : data 23040 = (37, 36, 11, 9) := by
  have h : verify 21120 (36, 36, 11, 9) samples23040 = true := by decide +kernel
  exact verify_sound _ _ _ at21120 h (23040, _) (by decide +kernel)

private def samples24960 : List (ℕ × Row) :=
  [(23136, (37, 36, 11, 9)), (23232, (37, 36, 11, 9)), (23328, (37, 36, 11, 9)),
    (23424, (38, 36, 11, 9)), (23520, (38, 36, 11, 9)), (23616, (38, 37, 11, 9)),
    (23712, (38, 37, 11, 9)), (23808, (38, 37, 11, 9)), (23904, (38, 37, 11, 9)),
    (24000, (38, 37, 11, 9)), (24096, (38, 37, 11, 9)), (24192, (38, 37, 11, 9)),
    (24288, (38, 37, 11, 9)), (24384, (38, 37, 11, 9)), (24480, (38, 37, 11, 9)),
    (24576, (38, 37, 11, 9)), (24672, (38, 38, 11, 9)), (24768, (38, 39, 11, 9)),
    (24864, (38, 39, 11, 9)), (24960, (38, 39, 11, 9))]

private theorem at24960 : data 24960 = (38, 39, 11, 9) := by
  have h : verify 23040 (37, 36, 11, 9) samples24960 = true := by decide +kernel
  exact verify_sound _ _ _ at23040 h (24960, _) (by decide +kernel)

private def samples26880 : List (ℕ × Row) :=
  [(25056, (38, 39, 11, 9)), (25152, (38, 39, 11, 9)), (25248, (38, 39, 11, 9)),
    (25344, (38, 39, 11, 9)), (25440, (38, 39, 11, 9)), (25536, (38, 39, 11, 9)),
    (25632, (38, 39, 11, 9)), (25728, (38, 39, 11, 9)), (25824, (39, 39, 11, 9)),
    (25920, (39, 39, 11, 9)), (26016, (39, 39, 11, 9)), (26112, (39, 39, 11, 9)),
    (26208, (39, 39, 11, 9)), (26304, (39, 39, 11, 9)), (26400, (39, 39, 11, 9)),
    (26496, (39, 39, 11, 9)), (26592, (39, 39, 11, 9)), (26688, (39, 39, 11, 9)),
    (26784, (39, 39, 11, 9)), (26880, (39, 39, 11, 9))]

private theorem at26880 : data 26880 = (39, 39, 11, 9) := by
  have h : verify 24960 (38, 39, 11, 9) samples26880 = true := by decide +kernel
  exact verify_sound _ _ _ at24960 h (26880, _) (by decide +kernel)

private def samples28800 : List (ℕ × Row) :=
  [(26976, (39, 39, 11, 9)), (27072, (39, 39, 11, 9)), (27168, (39, 39, 11, 9)),
    (27264, (39, 39, 11, 9)), (27360, (39, 39, 11, 9)), (27456, (39, 39, 11, 9)),
    (27552, (39, 39, 11, 9)), (27648, (39, 39, 11, 9)), (27744, (39, 39, 11, 9)),
    (27840, (39, 39, 11, 9)), (27936, (39, 39, 11, 9)), (28032, (39, 40, 11, 9)),
    (28128, (39, 40, 11, 9)), (28224, (39, 40, 11, 9)), (28320, (39, 40, 11, 9)),
    (28416, (39, 40, 11, 9)), (28512, (39, 40, 11, 9)), (28608, (39, 40, 11, 9)),
    (28704, (39, 40, 11, 9)), (28800, (39, 40, 11, 9))]

private theorem at28800 : data 28800 = (39, 40, 11, 9) := by
  have h : verify 26880 (39, 39, 11, 9) samples28800 = true := by decide +kernel
  exact verify_sound _ _ _ at26880 h (28800, _) (by decide +kernel)

private def samples30000 : List (ℕ × Row) :=
  [(28896, (39, 40, 11, 9)), (28992, (39, 40, 11, 9)), (29088, (39, 40, 11, 9)),
    (29184, (39, 41, 11, 9)), (29280, (39, 41, 11, 9)), (29376, (40, 42, 12, 10)),
    (29472, (40, 42, 12, 10)), (29568, (40, 42, 12, 10)), (29664, (40, 42, 12, 10)),
    (29760, (40, 42, 12, 10)), (29856, (40, 42, 12, 10)), (29952, (40, 42, 12, 10)),
    (30000, (40, 42, 12, 10))]

private theorem at30000 : data 30000 = (40, 42, 12, 10) := by
  have h : verify 28800 (39, 40, 11, 9) samples30000 = true := by decide +kernel
  exact verify_sound _ _ _ at28800 h (30000, _) (by decide +kernel)

private def aset (b X : ℕ) :=
  (range (X + 1)).filter (fun i ↦ pass b i = true)

private def joint (X : ℕ) :=
  (range (X + 1)).filter (fun i ↦ both i = true)

private def cset (X : ℕ) :=
  (range (X + 1)).filter (fun i ↦ car i = true)

private theorem actual (X : ℕ) :
    ((aset 2 X).card, (aset 3 X).card, (joint X).card, (cset X).card) = data X := by
  simp only [aset, joint, cset, data, Nat.count_eq_card_filter_range]

private theorem inter (X : ℕ) : aset 2 X ∩ aset 3 X = joint X := by
  ext n
  simp [aset, joint, both]; tauto

private def hits : Finset ℕ :=
  { 561, 1105, 1729, 2465, 2701, 2821, 6601, 8911, 10585, 15841, 18721, 29341 }

private theorem allHits : joint 30000 = hits := by
  apply Eq.symm; apply eq_of_subset_of_card_le
  · intro n hn;
    exact
      mem_filter.mpr
        ⟨mem_range.mpr ((by decide +kernel : ∀ n ∈ hits, n < 30001) n hn),
          (by decide +kernel : ∀ n ∈ hits, both n = true) n hn⟩
  · have card (n : ℕ) (r : Row) (e : data n = r) : (joint n).card = r.2.2.1 :=
      congrArg (fun z : Row ↦ z.2.2.1) ((actual n).trans e)
    rw [card _ _ at30000]; decide +kernel

private theorem firstWitness :
    ∀ n ∈ ({ 2701, 18721 } : Finset ℕ), IsLeast {b : ℕ | 0 < b ∧ ¬b ^ n ≡ b [MOD n]} 5 := by
  intro n hn;
  have e : ∀ b, congr b n = true ↔ b ^ n ≡ b [MOD n] := by
    intro b
    simp [congr, Nat.powMod_def, Nat.ModEq]
  constructor
  · refine ⟨by decide, ?_⟩; rw [← e];
    exact (by decide +kernel : ∀ n ∈ ({ 2701, 18721 } : Finset ℕ), congr 5 n ≠ true) n hn
  · intro b hb; by_contra! h; apply hb.2; apply (e b).mp
    exact
      (by decide +kernel : ∀ n ∈ ({ 2701, 18721 } : Finset ℕ), ∀ k : Fin 5, congr k n = true)
        n hn ⟨b, h⟩

/-- **Simultaneous Fermat pseudoprimes to bases two and three through thirty thousand**

Only odd composite integers $3\le n\le X$ are counted. A base $b$ passes when
$b^n\equiv b\pmod n$, without a coprimality restriction. For $X=1000,5000,10000,20000,30000$
the counts for base two, base three, both bases and Carmichael numbers are respectively
$(3,6,1,1),(16,18,6,5),(22,25,8,7),(36,36,11,9),(40,42,12,10)$.
Through 30000 the simultaneous passes are $561,1105,1729,2465,2701,2821,6601,8911,$
$10585,15841,18721,29341$. Only 561 is not coprime to three. Only 2701 and 18721 are not
Carmichael, and for each the least positive base failing the congruence is five.

Source: Carl Pomerance, [Carmichael numbers](https://math.dartmouth.edu/~carlp/carmsurvey.pdf#page=2),
§§2–3, pp. 200–201. The two-base census uses the Fermat congruence and Korselt's criterion
on the finite interval, not a density estimate. -/
public theorem simultaneous_fermat_pseudoprimes_through_thirty_thousand :
    let P (b X : ℕ) :=
      (range (X + 1)).filter fun n ↦ 2 < n ∧ n % 2 = 1 ∧ ¬n.Prime ∧ b ^ n ≡ b [MOD n]
    letI _decCarmInCensus : DecidablePred Nat.IsCarmichael := fun _ ↦
      Classical.propDecidable _
    let C (X : ℕ) := (range (X + 1)).filter Nat.IsCarmichael
    let X : Fin 5 → ℕ := ![1000, 5000, 10000, 20000, 30000]
    let I := P 2 30000 ∩ P 3 30000
    (∀ i : Fin 5,
        ((P 2 (X i)).card, (P 3 (X i)).card, (P 2 (X i) ∩ P 3 (X i)).card, (C (X i)).card) =
          ![(3, 6, 1, 1), (16, 18, 6, 5), (22, 25, 8, 7), (36, 36, 11, 9), (40, 42, 12, 10)]
            i) ∧
      I = { 561, 1105, 1729, 2465, 2701, 2821, 6601, 8911, 10585, 15841, 18721, 29341 } ∧
        I.filter (fun n ↦ ¬n.Coprime 3) = { 561 } ∧
          I \ C 30000 = { 2701, 18721 } ∧
            ∀ n ∈ ({ 2701, 18721 } : Finset ℕ),
              IsLeast {b : ℕ | 0 < b ∧ ¬b ^ n ≡ b [MOD n]} 5 := by
  intro P C X I
  have pe (b x : ℕ) : P b x = aset b x := filter_congr (fun n _ ↦ (pass_spec b n).symm)
  have ce (x : ℕ) : C x = cset x := by
    classical dsimp only [C, cset]; apply filter_congr; intro n _; exact (car_spec n).symm
  have ie : I = hits := by change P 2 30000 ∩ P 3 30000 = hits; rw [pe, pe, inter, allHits]
  refine ⟨?_, ie, ?_, ?_, firstWitness⟩
  · intro i; simp only [pe, ce, inter, actual]; fin_cases i
    · exact at1000
    · exact at5000
    · exact at10000
    · exact at20000
    · exact at30000
  · rw [ie]; decide +kernel
  · rw [ie, ce]; ext n;
    simp only [mem_sdiff, mem_insert, mem_singleton, cset, mem_filter, mem_range]
    by_cases h : n ∈ hits
    · have lt := (by decide : ∀ n ∈ hits, n < 30001) n h
      have e : ∀ n ∈ hits, car n ≠ true ↔ n = 2701 ∨ n = 18721 := by decide +kernel
      simp [h, lt, e n h]
    · have n1 : n ≠ 2701 := fun e ↦ h (e ▸ (by decide : 2701 ∈ hits))
      have n2 : n ≠ 18721 := fun e ↦ h (e ▸ (by decide : 18721 ∈ hits))
      simp [h, n1, n2]

end MetaMathlibExt
