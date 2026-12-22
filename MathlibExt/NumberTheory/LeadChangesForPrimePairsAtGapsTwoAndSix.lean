/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
import Mathlib

/-! # A bounded race between prime pairs of two different gaps -/

namespace MetaMathlibExt

open Finset

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 10006) : smallPrime n = true ↔ n.Prime := by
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
  if n ≤ 10006 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private def C (x h : ℕ) :=
  Nat.count (fun p ↦ p.Prime ∧ (p + h).Prime) (x + 1)

private def incr (x h : ℕ) :=
  if testPrime x && testPrime (x + h) then 1 else 0

private theorem next (x h : ℕ) : C (x + 1) h = C x h + incr (x + 1) h := by
  have e : incr (x + 1) h = (if (x + 1).Prime ∧ (x + 1 + h).Prime then 1 else 0) := by
    unfold incr; by_cases h' : (x + 1).Prime ∧ (x + 1 + h).Prime <;> simp [test_spec, h']
  rw [e]; exact Nat.count_succ _ _

private def flag (a b : ℕ) :=
  if 2 * a = b then 0 else if b < 2 * a then 1 else 2

private def recEvt (x t : ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  if t = 0 ∨ t = s.1 then s else (t, x :: s.2)

private def history (n : ℕ) :=
  (List.range n).foldl (fun s k ↦ recEvt (k + 1) (flag (C (k + 1) 2) (C (k + 1) 6)) s) (0, [])

private theorem history_succ (n : ℕ) :
    history (n + 1) = recEvt (n + 1) (flag (C (n + 1) 2) (C (n + 1) 6)) (history n) := by
  simp [history, List.range_succ]

private def days (n t : ℕ) :=
  Nat.count (fun x ↦ 0 < x ∧ flag (C x 2) (C x 6) = t) (n + 1)

private abbrev Row :=
  ℕ × ℕ × ℕ × ℕ × ℕ × (ℕ × List ℕ)

private def data (n : ℕ) : Row :=
  (C n 2, C n 6, days n 0, days n 1, days n 2, history n)

private def step (x : ℕ) (s : Row) : Row :=
  let a := s.1 + incr x 2;
  let b := s.2.1 + incr x 6;
  let t := flag a b
  (a, b, s.2.2.1 + (if t = 0 then 1 else 0), s.2.2.2.1 + (if t = 1 then 1 else 0),
    s.2.2.2.2.1 + (if t = 2 then 1 else 0), recEvt x t s.2.2.2.2.2)

private theorem step_data (n : ℕ) : step (n + 1) (data n) = data (n + 1) := by
  simp only [data, step, days, ← next, history_succ, Nat.count_succ _ (n + 1),
    Nat.zero_lt_succ, true_and]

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

private def milestones : List ℕ :=
  [3, 593, 599, 607, 641, 653, 659, 727, 827, 947, 1061, 1103, 2339, 2351, 3389, 3761, 3767,
    6067, 6131, 6337, 6689, 8747, 8819, 9221, 9239, 9397, 9431, 9533, 9719, 9833]

private def past (x : ℕ) :=
  (milestones.filter (· ≤ x)).reverse

private theorem atZero : data 0 = (0, 0, 0, 0, 0, 0, past 0) := by decide +kernel

private def samples1000 : List (ℕ × Row) :=
  [(128, (10, 19, 10, 118, 0, 1, past 128)), (256, (17, 30, 22, 234, 0, 1, past 256)),
    (384, (21, 42, 24, 360, 0, 1, past 384)), (512, (24, 47, 58, 454, 0, 1, past 512)),
    (640, (28, 56, 100, 524, 16, 2, past 640)), (768, (30, 63, 156, 548, 64, 2, past 768)),
    (896, (35, 69, 166, 610, 120, 1, past 896)),
    (1000, (35, 74, 172, 654, 174, 2, past 1000))]

private theorem at1000 : data 1000 = (35, 74, 172, 654, 174, 2, past 1000) := by
  have h : verify 0 (0, 0, 0, 0, 0, 0, past 0) samples1000 = true := by decide +kernel
  exact verify_sound _ _ _ atZero h (1000, _) (by decide +kernel)

private def samples2000 : List (ℕ × Row) :=
  [(1128, (40, 83, 194, 686, 248, 2, past 1128)),
    (1256, (42, 88, 194, 686, 376, 2, past 1256)),
    (1384, (46, 96, 194, 686, 504, 2, past 1384)),
    (1512, (50, 105, 194, 686, 632, 2, past 1512)),
    (1640, (52, 111, 194, 686, 760, 2, past 1640)),
    (1768, (55, 117, 194, 686, 888, 2, past 1768)),
    (1896, (58, 123, 194, 686, 1016, 2, past 1896)),
    (2000, (61, 129, 194, 686, 1120, 2, past 2000))]

private theorem at2000 : data 2000 = (61, 129, 194, 686, 1120, 2, past 2000) := by
  have h : verify 1000 (35, 74, 172, 654, 174, 2, past 1000) samples2000 = true := by
    decide +kernel
  exact verify_sound _ _ _ at1000 h (2000, _) (by decide +kernel)

private def samples4000 : List (ℕ × Row) :=
  [(2128, (65, 133, 194, 686, 1248, 2, past 2128)),
    (2256, (68, 137, 194, 686, 1376, 2, past 2256)),
    (2384, (72, 146, 242, 688, 1454, 2, past 2384)),
    (2512, (72, 151, 242, 688, 1582, 2, past 2512)),
    (2640, (74, 153, 242, 688, 1710, 2, past 2640)),
    (2768, (78, 161, 242, 688, 1838, 2, past 2768)),
    (2896, (80, 165, 242, 688, 1966, 2, past 2896)),
    (3024, (82, 169, 242, 688, 2094, 2, past 3024)),
    (3152, (83, 171, 242, 688, 2222, 2, past 3152)),
    (3280, (86, 176, 242, 688, 2350, 2, past 3280)),
    (3408, (91, 181, 260, 708, 2440, 1, past 3408)),
    (3536, (94, 187, 268, 828, 2440, 1, past 3536)),
    (3664, (97, 192, 268, 956, 2440, 1, past 3664)),
    (3792, (99, 197, 296, 1050, 2446, 1, past 3792)),
    (3920, (102, 201, 320, 1154, 2446, 1, past 3920)),
    (4000, (103, 202, 320, 1234, 2446, 1, past 4000))]

private theorem at4000 : data 4000 = (103, 202, 320, 1234, 2446, 1, past 4000) := by
  have h : verify 2000 (61, 129, 194, 686, 1120, 2, past 2000) samples4000 = true := by
    decide +kernel
  exact verify_sound _ _ _ at2000 h (4000, _) (by decide +kernel)

private def samples6000 : List (ℕ × Row) :=
  [(4128, (108, 210, 320, 1362, 2446, 1, past 4128)),
    (4256, (112, 214, 320, 1490, 2446, 1, past 4256)),
    (4384, (115, 216, 320, 1618, 2446, 1, past 4384)),
    (4512, (117, 221, 320, 1746, 2446, 1, past 4512)),
    (4640, (120, 227, 320, 1874, 2446, 1, past 4640)),
    (4768, (122, 232, 320, 2002, 2446, 1, past 4768)),
    (4896, (124, 236, 320, 2130, 2446, 1, past 4896)),
    (5024, (128, 244, 320, 2258, 2446, 1, past 5024)),
    (5152, (129, 249, 320, 2386, 2446, 1, past 5152)),
    (5280, (131, 252, 320, 2514, 2446, 1, past 5280)),
    (5408, (131, 258, 320, 2642, 2446, 1, past 5408)),
    (5536, (136, 266, 320, 2770, 2446, 1, past 5536)),
    (5664, (139, 272, 320, 2898, 2446, 1, past 5664)),
    (5792, (140, 276, 320, 3026, 2446, 1, past 5792)),
    (5920, (143, 283, 332, 3142, 2446, 1, past 5920)),
    (6000, (143, 284, 332, 3222, 2446, 1, past 6000))]

private theorem at6000 : data 6000 = (143, 284, 332, 3222, 2446, 1, past 6000) := by
  have h : verify 4000 (103, 202, 320, 1234, 2446, 1, past 4000) samples6000 = true := by
    decide +kernel
  exact verify_sound _ _ _ at4000 h (6000, _) (by decide +kernel)

private def samples8000 : List (ℕ × Row) :=
  [(6128, (144, 288, 392, 3268, 2468, 2, past 6128)),
    (6256, (146, 290, 394, 3394, 2468, 1, past 6256)),
    (6384, (149, 301, 416, 3454, 2514, 2, past 6384)),
    (6512, (150, 302, 416, 3454, 2642, 2, past 6512)),
    (6640, (152, 305, 418, 3454, 2768, 2, past 6640)),
    (6768, (156, 308, 432, 3534, 2802, 1, past 6768)),
    (6896, (160, 312, 432, 3662, 2802, 1, past 6896)),
    (7024, (162, 318, 432, 3790, 2802, 1, past 7024)),
    (7152, (163, 320, 432, 3918, 2802, 1, past 7152)),
    (7280, (164, 325, 432, 4046, 2802, 1, past 7280)),
    (7408, (167, 325, 432, 4174, 2802, 1, past 7408)),
    (7536, (169, 330, 432, 4302, 2802, 1, past 7536)),
    (7664, (172, 334, 432, 4430, 2802, 1, past 7664)),
    (7792, (173, 337, 432, 4558, 2802, 1, past 7792)),
    (7920, (174, 343, 432, 4686, 2802, 1, past 7920)),
    (8000, (175, 344, 432, 4766, 2802, 1, past 8000))]

private theorem at8000 : data 8000 = (175, 344, 432, 4766, 2802, 1, past 8000) := by
  have h : verify 6000 (143, 284, 332, 3222, 2446, 1, past 6000) samples8000 = true := by
    decide +kernel
  exact verify_sound _ _ _ at6000 h (8000, _) (by decide +kernel)

private def samples10000 : List (ℕ × Row) :=
  [(8128, (177, 350, 432, 4894, 2802, 1, past 8128)),
    (8256, (179, 353, 432, 5022, 2802, 1, past 8256)),
    (8384, (180, 358, 432, 5150, 2802, 1, past 8384)),
    (8512, (182, 360, 432, 5278, 2802, 1, past 8512)),
    (8640, (185, 363, 432, 5406, 2802, 1, past 8640)),
    (8768, (185, 371, 438, 5506, 2824, 2, past 8768)),
    (8896, (188, 374, 444, 5578, 2874, 1, past 8896)),
    (9024, (191, 378, 450, 5700, 2874, 1, past 9024)),
    (9152, (192, 382, 450, 5828, 2874, 1, past 9152)),
    (9280, (193, 386, 472, 5916, 2892, 1, past 9280)),
    (9408, (195, 391, 478, 6026, 2904, 2, past 9408)),
    (9536, (199, 399, 536, 6082, 2918, 2, past 9536)),
    (9664, (200, 402, 536, 6082, 3046, 2, past 9664)),
    (9792, (203, 405, 602, 6132, 3058, 1, past 9792)),
    (9920, (204, 409, 668, 6150, 3102, 2, past 9920)),
    (10000, (205, 411, 706, 6150, 3144, 2, past 10000))]

private theorem at10000 : data 10000 = (205, 411, 706, 6150, 3144, 2, past 10000) := by
  have h : verify 8000 (175, 344, 432, 4766, 2802, 1, past 8000) samples10000 = true := by
    decide +kernel
  exact verify_sound _ _ _ at8000 h (10000, _) (by decide +kernel)

private theorem census {n : ℕ} {s : Row} (e : data n = s) :
    (C n 2, C n 6) = (s.1, s.2.1) ∧
      days n 0 = s.2.2.1 ∧
        days n 1 = s.2.2.2.1 ∧ days n 2 = s.2.2.2.2.1 ∧ (history n).2 = s.2.2.2.2.2.2 :=
  by subst s; simp [data]

private theorem wheelCounts :
    let w (h : ℕ) := ((range 2310).filter fun a ↦ a.Coprime 2310 ∧ (a + h).Coprime 2310).card
    (w 2, w 6) = (135, 270) :=
  by decide +kernel

private theorem pack (a b c : ℕ) (ha : a = 706) (hb : b = 6150) (hc : c = 3144) :
    (a, b, c) = (706, 6150, 3144) := by simp [*]

private theorem finishing (n : ℕ) :
    (history n).2.reverse = (past n).reverse ↔ (history n).2 = past n := by simp

/-- **Changes of strict leader for prime pairs at gaps two and six through 10000**

Let $C_h(x)$ count primes $p≤x$ for which $p+h$ is prime. Modulo 2310 there are 135 classes
coprime along with their translate by two, and 270 along with their translate by six.
For integers $1≤x≤10000$, $2C_2(x)-C_6(x)$ is positive 6150 times, zero 706 times and
negative 3144 times. A tie does not change the last strict leader. The first strict lead
is at 3 and the opposite side first leads at 593; there are 29 changes after the first lead.

Source: Andrew Granville and Greg Martin, [Prime number races](https://arxiv.org/pdf/math/0408319#page=36),
pp. 28 and 36–37, Tables 9–10. The complete finite sequence is computed for the two gaps;
the normalization does not require an estimate for either number of pairs. -/
public theorem lead_changes_for_prime_pairs_at_gaps_two_and_six :
    let c (x h : ℕ) := Nat.count (fun p ↦ p.Prime ∧ (p + h).Prime) (x + 1)
    let tag (x : ℕ) := if 2 * c x 2 = c x 6 then 0 else if c x 6 < 2 * c x 2 then 1 else 2
    let tally (t : ℕ) := Nat.count (fun x ↦ 0 < x ∧ tag x = t) 10001
    let changes (n : ℕ) : ℕ × List ℕ :=
      (List.range n).foldl
        (fun (s : ℕ × List ℕ) k ↦
          let t := tag (k + 1);
          if t = 0 ∨ t = s.1 then s else (t, (k + 1) :: s.2))
        (0, [])
    let wheel (h : ℕ) :=
      ((range 2310).filter fun a ↦ a.Coprime 2310 ∧ (a + h).Coprime 2310).card
    (wheel 2, wheel 6) = (135, 270) ∧
      (c 1000 2, c 1000 6) = (35, 74) ∧
        (c 10000 2, c 10000 6) = (205, 411) ∧
          (tally 0, tally 1, tally 2) = (706, 6150, 3144) ∧
            (changes 10000).2.reverse =
              [3, 593, 599, 607, 641, 653, 659, 727, 827, 947, 1061, 1103, 2339, 2351, 3389,
                3761, 3767, 6067, 6131, 6337, 6689, 8747, 8819, 9221, 9239, 9397, 9431, 9533,
                9719, 9833] := by
  intro c tag tally changes wheel
  have H := census at10000
  have E := (finishing 10000).2 H.2.2.2.2
  have p : (past 10000).reverse = milestones := by decide +kernel
  have head : (history 10000).2.reverse = milestones := E.trans p
  refine ⟨wheelCounts, (census at1000).1, H.1, ?_, ?_⟩
  · exact pack (tally 0) (tally 1) (tally 2) H.2.1 H.2.2.1 H.2.2.2.1
  · have link (n : ℕ) : changes n = history n := by rfl
    exact (congrArg (fun s : ℕ × List ℕ ↦ s.2.reverse) (link 10000)).trans head

end MetaMathlibExt
