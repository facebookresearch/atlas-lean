/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic

/-!
# The indices of two integral generators for minimal fields of degree sixteen
-/

namespace TwistedIndices
open Polynomial Finset
private noncomputable def P : List ℚ → ℚ[X]
  | [] => 0
  | a :: t => C a + X * P t

private lemma cf (l : List ℚ) (k : ℕ) : (P l).coeff k = l[k]?.getD 0 := by
  induction l generalizing k with
  | nil => simp [P]
  | cons a t ih =>
    cases k with
    | zero => simp [P]
    | succ k => simp [P, coeff_X_mul, ih]

private lemma bound (l : List ℚ) (m : ℕ) (lm : l.length ≤ m + 1) : (P l).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [cf, List.getElem?_eq_none (by omega)]; rfl

private lemma euclid (a b c q : List ℚ) (s : ℚ) (m n k : ℕ) (hk : k ≤ m)
    (lb : b.length ≤ n + 1) (lc : c.length ≤ k + 1) (lq : q.length ≤ m - n + 1)
    (hn : n ≤ m) (eq : P a = C s * P c + P b * P q) :
    (P a).resultant (P b) m n =
      (-1 : ℚ) ^ (n * m) * (b[n]?.getD 0) ^ (m - k) * s ^ n * (P b).resultant (P c) n k := by
  rw [eq,
    resultant_add_mul_left _ _ _ _ _ (by have := bound q (m - n) lq; omega)
      (bound b n lb),
    resultant_C_mul_left]
  have t := resultant_add_left_deg (P c) (P b) k n (m - k) (bound c k lc)
  rw [Nat.add_sub_of_le hk] at t; rw [t, resultant_comm (P c) (P b) k n, cf]
  have id : n * m = n * (m - k) + k * n := by
    rw [mul_comm k n, ← Nat.mul_add]; congr 1
    omega
  rw [id, pow_add]; ring

private def add : List ℚ → List ℚ → List ℚ
  | [], y => y
  | x, [] => x
  | x :: xs, y :: ys => (x + y) :: add xs ys

private def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: t, y => add (y.map (a * ·)) (0 :: mul t y)

private lemma addP (a b : List ℚ) : P (add a b) = P a + P b := by
  induction a generalizing b with
  | nil => simp [add, P]
  | cons a t ih =>
    cases b with
    | nil => simp [add, P]
    | cons b u => simp only [add, P, ih, map_add]; ring

private lemma scaleP (s : ℚ) (l : List ℚ) : P (l.map (s * ·)) = C s * P l := by
  induction l with
  | nil => simp [P]
  | cons a t ih => simp only [List.map_cons, P, ih, map_mul]; ring

private lemma mulP (a b : List ℚ) : P (mul a b) = P a * P b := by
  induction a with
  | nil => simp [mul, P]
  | cons a t ih => rw [mul, addP, scaleP, P, ih, P, map_zero]; ring

private lemma evalP (l : List ℚ) (k : ℕ) (hk : l.length ≤ k) (x : ℕ) :
    k ≤ x → (P l).coeff x = 0 := by
  intro h; rw [cf, List.getElem?_eq_none (by omega)]; rfl

private def same (a b : List ℚ) : Bool :=
  (List.range (max a.length b.length)).all fun i => decide (a[i]?.getD 0 = b[i]?.getD 0)

private lemma sameP {a b : List ℚ} (h : same a b = true) : P a = P b := by
  ext i; by_cases le : i < max a.length b.length
  · rw [cf, cf]; exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr le))
  · rw [evalP a (max a.length b.length) (le_max_left ..) i (by omega),
      evalP b (max a.length b.length) (le_max_right ..) i (by omega)]

private def cert (a b c q : List ℚ) (s : ℚ) : Bool :=
  same a (add (c.map (s * ·)) (mul b q))

private lemma certified {a b c q : List ℚ} {s : ℚ} (h : cert a b c q s = true) :
    P a = C s * P c + P b * P q := by rw [sameP h, addP, scaleP, mulP]

private def deriv (a : List ℚ) : List ℚ :=
  (List.range (a.length - 1)).map (fun i => ((i + 1 : ℕ) : ℚ) * a[i + 1]?.getD 0)

private lemma derivP (a : List ℚ) : (P a).derivative = P (deriv a) := by
  ext i; rw [coeff_derivative, cf, cf]; by_cases h : i < a.length - 1
  · simp [deriv, h, mul_comm]
  · have h' : a.length ≤ i + 1 := by omega
    have h0 : (deriv a)[i]? = none :=
      List.getElem?_eq_none (by simpa [deriv] using (Nat.le_of_not_gt h))
    rw [h0, List.getElem?_eq_none h']; simp

private def octic : List ℚ :=
  [1, -20, 656, 496, 382, 44, 32, 8, 1]

private def octicDer : List ℚ :=
  [-20, 1312, 1488, 1528, 220, 192, 56, 8]

private def octicR0 : List ℚ :=
  [7, -363, 612, 238, 327, -15, 2]

private def octicR1 : List ℚ :=
  [-71, 3723, -5426, -2454, -3283, -41]

private def octicR2 : List ℚ :=
  [260809, -13675444, 20149082, 8788660, 11961841]

private def octicR3 : List ℚ :=
  [-1274513, 84053450, 107449902, 84163316]

private def octicR4 : List ℚ :=
  [4025689, -173761328, 407906078]

private def octicR5 : List ℚ :=
  [-42105547, 2259180710]

private def octicR6 : List ℚ :=
  [1]

private lemma octicDisc : (P octic).discr = 1026354160236953752863523209216 := by
  have deg : (P octic).natDegree = 8 :=
    Nat.le_antisymm (bound _ _ (by decide))
      (le_natDegree_of_ne_zero (by rw [cf]; decide : (P octic).coeff 8 ≠ 0))
  have lead : (P octic).leadingCoeff = 1 := by rw [← coeff_natDegree, deg, cf]; decide
  have s0 :=
    euclid octic octicDer octicR0 [1 / 8, 1 / 8] (1 / 2) 8 7 6 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s1 :=
    euclid octicDer octicR0 octicR1 [58, 4] (6) 7 6 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (certified (by decide +kernel))
  have s2 :=
    euclid octicR0 octicR1 octicR2 [7181 / 1681, -2 / 41] (2 / 1681) 6 5 4 (by decide)
      (by decide) (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s3 :=
    euclid octicR1 octicR2 octicR3 [-38910388943 / 143085640109281, -41 / 11961841]
      (8552928 / 143085640109281) 5 4 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (certified (by decide +kernel))
  have s4 :=
    euclid octicR2 octicR3 octicR4
      [-272807937196511 / 3541731880057928, 11961841 / 84163316]
      (143085640109281 / 3541731880057928) 4 3 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (certified (by decide +kernel))
  have s5 :=
    euclid octicR3 octicR4 octicR5
      [14613449415837001 / 41596842117335521, 42081658 / 203953039]
      (2656298910043446 / 41596842117335521) 3 2 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (certified (by decide +kernel))
  have s6 :=
    euclid octicR4 octicR5 octicR6
      [-187691565911384107 / 2551948740218052050, 203953039 / 1129590355]
      (2370495922074288386770921 / 2551948740218052050) 2 1 0 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have res :=
    resultant_deriv (f := P octic)
      (natDegree_pos_iff_degree_pos.mp (deg ▸ (by decide : 0 < 8)))
  rw [deg, lead, derivP, show deriv octic = octicDer by
  decide +kernel] at res
  norm_num at res
  rw [s0, s1, s2, s3, s4, s5, s6, show P octicR6 = C 1 by simp [octicR6, P],
    resultant_C_right] at res
  norm_num [octicDer, octicR0, octicR1, octicR2, octicR3, octicR4, octicR5,
    octicR6] at res
  exact res.symm

private def first : List ℚ :=
  [1, 0, -20, 0, 656, 0, 496, 0, 382, 0, 44, 0, 32, 0, 8, 0, 1]

private def firstDer : List ℚ :=
  [0, -40, 0, 2624, 0, 2976, 0, 3056, 0, 440, 0, 384, 0, 112, 0, 16]

private def firstR0 : List ℚ :=
  [2, 0, -35, 0, 984, 0, 620, 0, 382, 0, 33, 0, 16, 0, 2]

private def firstR1 : List ℚ :=
  [0, -7, 0, 363, 0, -612, 0, -238, 0, -327, 0, 15, 0, -2]

private def firstR2 : List ℚ :=
  [2, 0, -42, 0, 1347, 0, 8, 0, 144, 0, -294, 0, 31]

private def firstR3 : List ℚ :=
  [0, -71, 0, 3723, 0, -5426, 0, -2454, 0, -3283, 0, -41]

private def firstR4 : List ℚ :=
  [82, 0, -3923, 0, 170640, 0, -167878, 0, -70170, 0, -113827]

private def firstR5 : List ℚ :=
  [0, -260809, 0, 13675444, 0, -20149082, 0, -8788660, 0, -11961841]

private def firstR6 : List ℚ :=
  [11961841, 0, -210234100, 0, 5908948586, 0, 3480239188, 0, 1963712425]

private def firstR7 : List ℚ :=
  [0, -1274513, 0, 84053450, 0, 107449902, 0, 84163316]

private def firstR8 : List ℚ :=
  [84163316, 0, -1269973575, 0, 27776652686, 0, 6847421138]

private def firstR9 : List ℚ :=
  [0, -4025689, 0, 173761328, 0, -407906078]

private def firstR10 : List ℚ :=
  [407906078, 0, -6482581177, 0, 148759376917]

private def firstR11 : List ℚ :=
  [0, -42105547, 0, 2259180710]

private def firstR12 : List ℚ :=
  [4518361420, 0, -41096359489]

private def firstR13 : List ℚ :=
  [0, 1]

private def firstR14 : List ℚ :=
  [1]

private lemma firstDisc :
    (P first).discr = 69035809979479001662378803007775802038111219857404704019884015616 := by
  have deg : (P first).natDegree = 16 :=
    Nat.le_antisymm (bound _ _ (by decide))
      (le_natDegree_of_ne_zero (by rw [cf]; decide : (P first).coeff 16 ≠ 0))
  have lead : (P first).leadingCoeff = 1 := by rw [← coeff_natDegree, deg, cf]; decide
  have s0 :=
    euclid first firstDer firstR0 [0, 1 / 16] (1 / 2) 16 15 14 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s1 :=
    euclid firstDer firstR0 firstR1 [0, 8] (8) 15 14 13 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s2 :=
    euclid firstR0 firstR1 firstR2 [0, -1] (1) 14 13 12 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s3 :=
    euclid firstR1 firstR2 firstR3 [0, -2 / 31] (3 / 31) 13 12 11 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s4 :=
    euclid firstR2 firstR3 firstR4 [0, -31 / 41] (1 / 41) 12 11 10 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s5 :=
    euclid firstR3 firstR4 firstR5 [0, 41 / 113827] (31 / 113827) 11 10 9 (by decide)
      (by decide) (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s6 :=
    euclid firstR4 firstR5 firstR6 [0, 113827 / 11961841] (82 / 11961841) 10 9 8
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s7 :=
    euclid firstR5 firstR6 firstR7 [0, -11961841 / 1963712425] (289575888 / 1963712425) 9
      8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s8 :=
    euclid firstR6 firstR7 firstR8 [0, 1963712425 / 84163316] (11961841 / 84163316) 8 7 6
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s9 :=
    euclid firstR7 firstR8 firstR9 [0, 42081658 / 3423710569] (1963712425 / 3423710569) 7
      6 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s10 :=
    euclid firstR8 firstR9 firstR10 [0, -3423710569 / 203953039] (42081658 / 203953039) 6
      5 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s11 :=
    euclid firstR9 firstR10 firstR11 [0, -407906078 / 148759376917]
      (10271131707 / 148759376917) 5 4 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (certified (by decide +kernel))
  have s12 :=
    euclid firstR10 firstR11 firstR12 [0, 148759376917 / 2259180710]
      (203953039 / 2259180710) 4 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (certified (by decide +kernel))
  have s13 :=
    euclid firstR11 firstR12 firstR13 [0, -2259180710 / 41096359489]
      (8477410264879222717 / 41096359489) 3 2 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (certified (by decide +kernel))
  have s14 :=
    euclid firstR12 firstR13 firstR14 [0, -41096359489] (4518361420) 2 1 0 (by decide)
      (by decide) (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have res :=
    resultant_deriv (f := P first)
      (natDegree_pos_iff_degree_pos.mp (deg ▸ (by decide : 0 < 16)))
  rw [deg, lead, derivP, show deriv first = firstDer by
  decide +kernel] at res
  norm_num at res
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    show P firstR14 = C 1 by
  simp [firstR14, P], resultant_C_right] at res
  norm_num [firstDer, firstR0, firstR1, firstR2, firstR3, firstR4, firstR5, firstR6,
    firstR7, firstR8, firstR9, firstR10, firstR11, firstR12, firstR13, firstR14] at res
  exact res.symm

private def second : List ℚ :=
  [6561, 0, 43740, 0, 478224, 0, -120528, 0, 30942, 0, -1188, 0, 288, 0, -24, 0, 1]

private def secondDer : List ℚ :=
  [0, 87480, 0, 1912896, 0, -723168, 0, 247536, 0, -11880, 0, 3456, 0, -336, 0, 16]

private def secondR0 : List ℚ :=
  [4374, 0, 25515, 0, 239112, 0, -50220, 0, 10314, 0, -297, 0, 48, 0, -2]

private def secondR1 : List ℚ :=
  [0, 5103, 0, 88209, 0, 49572, 0, -6426, 0, 2943, 0, 45, 0, 2]

private def secondR2 : List ℚ :=
  [1458, 0, 10206, 0, 109107, 0, -216, 0, 1296, 0, 882, 0, 31]

private def secondR3 : List ℚ :=
  [0, 17253, 0, 301563, 0, 146502, 0, -22086, 0, 9849, 0, -41]

private def secondR4 : List ℚ :=
  [19926, 0, 317763, 0, 4607280, 0, 1510902, 0, -210510, 0, 113827]

private def secondR5 : List ℚ :=
  [0, 21125529, 0, 369236988, 0, 181341738, 0, -26365980, 0, 11961841]

private def secondR6 : List ℚ :=
  [968909121, 0, 5676320700, 0, 53180537274, 0, -10440717564, 0, 1963712425]

private def secondR7 : List ℚ :=
  [0, 34411851, 0, 756481050, 0, -322349706, 0, 84163316]

private def secondR8 : List ℚ :=
  [2272409532, 0, 11429762175, 0, 83329958058, 0, -6847421138]

private def secondR9 : List ℚ :=
  [0, 36231201, 0, 521283984, 0, 407906078]

private def secondR10 : List ℚ :=
  [3671154702, 0, 19447743531, 0, 148759376917]

private def secondR11 : List ℚ :=
  [0, 126316641, 0, 2259180710]

private def secondR12 : List ℚ :=
  [13555084260, 0, 41096359489]

private def secondR13 : List ℚ :=
  [0, -1]

private def secondR14 : List ℚ :=
  [1]

private lemma secondDisc :
    (P second).discr =
      2 ^ 80 * 3 ^ 144 * 53 ^ 8 * 7549 ^ 4 := by
  have deg : (P second).natDegree = 16 :=
    Nat.le_antisymm (bound _ _ (by decide))
      (le_natDegree_of_ne_zero (by rw [cf]; decide : (P second).coeff 16 ≠ 0))
  have lead : (P second).leadingCoeff = 1 := by rw [← coeff_natDegree, deg, cf]; decide
  have s0 :=
    euclid second secondDer secondR0 [0, 1 / 16] (3 / 2) 16 15 14 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s1 :=
    euclid secondDer secondR0 secondR1 [0, -8] (24) 15 14 13 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s2 :=
    euclid secondR0 secondR1 secondR2 [0, -1] (3) 14 13 12 (by decide) (by decide)
      (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s3 :=
    euclid secondR1 secondR2 secondR3 [0, 2 / 31] (9 / 31) 13 12 11 (by decide)
      (by decide) (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s4 :=
    euclid secondR2 secondR3 secondR4 [0, -31 / 41] (3 / 41) 12 11 10 (by decide)
      (by decide) (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s5 :=
    euclid secondR3 secondR4 secondR5 [0, -41 / 113827] (93 / 113827) 11 10 9 (by decide)
      (by decide) (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have s6 :=
    euclid secondR4 secondR5 secondR6 [0, 113827 / 11961841] (246 / 11961841) 10 9 8
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s7 :=
    euclid secondR5 secondR6 secondR7 [0, 11961841 / 1963712425] (868727664 / 1963712425)
      9 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s8 :=
    euclid secondR6 secondR7 secondR8 [0, 1963712425 / 84163316] (35885523 / 84163316) 8 7
      6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (certified (by decide +kernel))
  have s9 :=
    euclid secondR7 secondR8 secondR9 [0, -42081658 / 3423710569]
      (5891137275 / 3423710569) 7 6 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (certified (by decide +kernel))
  have s10 :=
    euclid secondR8 secondR9 secondR10 [0, -3423710569 / 203953039]
      (126244974 / 203953039) 6 5 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (certified (by decide +kernel))
  have s11 :=
    euclid secondR9 secondR10 secondR11 [0, 407906078 / 148759376917]
      (30813395121 / 148759376917) 5 4 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (certified (by decide +kernel))
  have s12 :=
    euclid secondR10 secondR11 secondR12 [0, 148759376917 / 2259180710]
      (611859117 / 2259180710) 4 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (certified (by decide +kernel))
  have s13 :=
    euclid secondR11 secondR12 secondR13 [0, 2259180710 / 41096359489]
      (25432230794637668151 / 41096359489) 3 2 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (certified (by decide +kernel))
  have s14 :=
    euclid secondR12 secondR13 secondR14 [0, -41096359489] (13555084260) 2 1 0 (by decide)
      (by decide) (by decide) (by decide) (by decide) (certified (by decide +kernel))
  have res :=
    resultant_deriv (f := P second)
      (natDegree_pos_iff_degree_pos.mp (deg ▸ (by decide : 0 < 16)))
  rw [deg, lead, derivP, show deriv second = secondDer by
  decide +kernel] at res
  norm_num at res
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    show P secondR14 = C 1 by
  simp [secondR14, P], resultant_C_right] at res
  norm_num [secondDer, secondR0, secondR1, secondR2, secondR3, secondR4, secondR5,
    secondR6, secondR7, secondR8, secondR9, secondR10, secondR11, secondR12, secondR13,
    secondR14] at res
  norm_num; exact res.symm

private noncomputable def rootsPoly {K : Type*} [Field K] (l : List K) : K[X] :=
  (l.map (fun x => X - C x)).prod

private def distances {K : Type*} [Field K] (z : K) (l : List K) : K :=
  (l.map (z - ·)).prod

private def delta {K : Type*} [Field K] : List K → K
  | [] => 1
  | a :: l => distances a l ^ 2 * delta l

private lemma monicRoots {K : Type*} [Field K] (l : List K) : (rootsPoly l).Monic := by
  induction l with
  | nil => simp [rootsPoly]
  | cons a l ih => exact (monic_X_sub_C a).mul ih

private lemma degRoots {K : Type*} [Field K] (l : List K) :
    (rootsPoly l).natDegree = l.length := by
  induction l with
  | nil => simp [rootsPoly]
  | cons a l ih =>
    change ((X - C a) * rootsPoly l).natDegree = _
    rw [natDegree_mul (X_sub_C_ne_zero _) (monicRoots l).ne_zero, natDegree_X_sub_C, ih,
      List.length_cons, Nat.add_comm]

private lemma evalRoots {K : Type*} [Field K] (l : List K) (x : K) :
    (rootsPoly l).eval x = distances x l := by
  induction l with
  | nil => simp [rootsPoly, distances]
  | cons a l ih => change eval x ((X - C a) * rootsPoly l) = _; simp [distances, ih]

private lemma evalZ {K : Type*} [Field K] {l : List K} {x : K} (h : x ∈ l) :
    (rootsPoly l).eval x = 0 := by
  rw [evalRoots, distances, List.prod_eq_zero]
  exact List.mem_map.mpr ⟨x, h, sub_self _⟩

private lemma signedDistances {K : Type*} [Field K] (a : K) (l : List K) :
    (l.map (fun b => b - a)).prod = (-1 : K) ^ l.length * distances a l := by
  induction l with
  | nil => simp [distances]
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
    change _ = _ * ((a - b) * distances a l); ring

private lemma productDer {K : Type*} [Field K] (l : List K) :
    (l.map (rootsPoly l).derivative.eval).prod =
      (-1 : K) ^ (l.length.choose 2) * delta l := by
  induction l with
  | nil => simp [delta]
  | cons a l ih =>
    let g := rootsPoly l; let f := rootsPoly (a :: l)
    have der : f.derivative = g + (X - C a) * g.derivative := by
      change derivative ((X - C a) * g) = _; simp [derivative_mul]
    have mult :
      (l.map f.derivative.eval).prod =
        ((l.map (fun b => b - a)).prod) * (l.map g.derivative.eval).prod := by
      rw [← List.prod_map_mul]; apply congrArg List.prod; apply List.map_congr_left
      intro b hb; rw [der, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      change (rootsPoly l).eval b + _ = _; rw [evalZ hb, zero_add]
    change f.derivative.eval a * (l.map f.derivative.eval).prod = _
    rw [mult, der, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      add_zero, evalRoots, signedDistances]
    change _ * (_ * (l.map (rootsPoly l).derivative.eval).prod) = _
    rw [ih, delta, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    ring

private lemma resRoots {K : Type*} [Field K] (l : List K) (g : K[X]) (n : ℕ)
    (dn : g.natDegree ≤ n) : (rootsPoly l).resultant g l.length n = (l.map g.eval).prod := by
  induction l with
  | nil => simp [rootsPoly]
  | cons a l ih =>
    change ((X - C a) * rootsPoly l).resultant g (l.length + 1) n = _
    rw [show l.length + 1 = (X - C a).natDegree + (rootsPoly l).natDegree by
        rw [natDegree_X_sub_C, degRoots, add_comm],
      resultant_mul_left _ _ _ _ dn, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ dn,
      degRoots, ih]
    rfl

private lemma discrRoots {K : Type*} [Field K] (l : List K) :
    (rootsPoly l).discr = delta l := by
  cases l with
  | nil => change (1 : K[X]).discr = 1; rw [← C_1, discr_C]
  | cons a l =>
    let s := a :: l; have d := degRoots s
    have res :=
      resultant_deriv (f := rootsPoly s)
        (natDegree_pos_iff_degree_pos.mp (by rw [d]; exact Nat.succ_pos _))
    rw [d, (monicRoots s).leadingCoeff, mul_one,
      resRoots _ _ _ (by rw [← d]; exact natDegree_derivative_le _), productDer] at res
    rw [Nat.choose_two_right] at res
    exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) res).symm

private def pairs {K : Type*} [Field K] : List K → List K
  | [] => []
  | a :: l => a :: (-a) :: pairs l

private lemma distPair {K : Type*} [Field K] (c z a : K) (ha : z ^ 2 = c * a)
    {ys rs : List K} (h : List.Forall₂ (fun y r => y ^ 2 = c * r) ys rs) :
    distances z (pairs ys) = c ^ rs.length * distances a rs := by
  induction h with
  | nil => simp [pairs, distances]
  | @cons y r ys rs hy _ ih =>
    change (z - y) * ((z - -y) * distances z (pairs ys)) = _
    rw [← mul_assoc, show (z - y) * (z - -y) = c * (a - r) by linear_combination ha - hy,
      ih, List.length_cons, pow_succ]
    change _ = _ * ((a - r) * distances a rs); ring

private lemma pairFormula {K : Type*} [Field K] (c : K) {ys rs : List K}
    (h : List.Forall₂ (fun y r => y ^ 2 = c * r) ys rs) :
    delta (pairs ys) =
      c ^ (rs.length * (2 * rs.length - 1)) * 4 ^ rs.length * rs.prod * (delta rs) ^ 2 := by
  induction h with
  | nil => simp [pairs, delta]
  | @cons y r ys rs hy tail ih =>
    let n := rs.length
    have ex : (n + 1) * (2 * (n + 1) - 1) = 1 + 4 * n + n * (2 * n - 1) := by
      cases n with
      | zero => decide
      | succ n =>
        simp only [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
          show 2 * (n + 1 + 1) - 1 = 2 * n + 3 by
        omega]
        ring
    change
      ((y - -y) * distances y (pairs ys)) ^ 2 *
          (distances (-y) (pairs ys) ^ 2 * delta (pairs ys)) =
        _
    rw [distPair c y r hy tail, distPair c (-y) r (by simpa using hy) tail, ih,
      List.length_cons, List.prod_cons, delta]
    change _ = c ^ ((n + 1) * (2 * (n + 1) - 1)) * 4 ^ (n + 1) * _ * _
    rw [ex, pow_add, pow_add, pow_mul, pow_succ (4 : K) n]; ring_nf; rw [hy]; ring

private lemma constRoots {K : Type*} [Field K] (rs : List K) :
    rs.prod = (-1 : K) ^ rs.length * (rootsPoly rs).eval 0 := by
  have e := signedDistances 0 rs; simpa [← evalRoots] using e

private lemma pairedDiscriminant {K : Type*} [Field K] (c : K) {ys rs : List K}
    (h : List.Forall₂ (fun y r => y ^ 2 = c * r) ys rs) :
    (rootsPoly (pairs ys)).discr =
      c ^ (rs.length * (2 * rs.length - 1)) * 4 ^ rs.length * (-1) ^ rs.length *
          (rootsPoly rs).eval 0 *
        (rootsPoly rs).discr ^ 2 :=
  by rw [discrRoots, discrRoots, pairFormula c h]; nth_rw 1 [constRoots rs]; ring

private def value {K : Type*} [Field K] (x : K) : K :=
  x ^ 8 + 8 * x ^ 7 + 32 * x ^ 6 + 44 * x ^ 5 + 382 * x ^ 4 + 496 * x ^ 3 + 656 * x ^ 2 -
      20 * x +
    1

private def twist {K : Type*} [Field K] (c x : K) : K :=
  x ^ 16 + 8 * c * x ^ 14 + 32 * c ^ 2 * x ^ 12 + 44 * c ^ 3 * x ^ 10 +
            382 * c ^ 4 * x ^ 8 +
          496 * c ^ 5 * x ^ 6 +
        656 * c ^ 6 * x ^ 4 -
      20 * c ^ 7 * x ^ 2 +
    c ^ 8

private lemma evalTwist {K : Type*} [Field K] (c x : K) (hc : c ≠ 0) :
    twist c x = c ^ 8 * value (x ^ 2 / c) := by dsimp [twist, value]; field_simp

private lemma scaleRoot {K : Type*} [Field K] [CharZero K] (x : K)
    (h : value (-3 * x ^ 2) = 0) : twist (-3) (3 * x) = 0 := by
  have e := evalTwist (-3 : K) (3 * x) (by norm_num)
  rw [show (3 * x) ^ 2 / (-3) = -3 * x ^ 2 by ring_nf, h, mul_zero] at e; exact e

private lemma pairProduct {K : Type*} [Field K] (c : K) {ys rs : List K}
    (h : List.Forall₂ (fun y r => y ^ 2 = c * r) ys rs) :
    rootsPoly (pairs ys) = (rs.map (fun r => X ^ 2 - C (c * r))).prod := by
  induction h with
  | nil => simp [pairs, rootsPoly]
  | @cons y r ys rs hy _ ih =>
    change
      (X - C y) * ((X - C (-y)) * rootsPoly (pairs ys)) =
        (X ^ 2 - C (c * r)) * (rs.map (fun r => X ^ 2 - C (c * r))).prod
    rw [← mul_assoc,
      show (X - C y) * (X - C (-y)) = X ^ 2 - C (c * r) by
        rw [← hy, map_pow, map_neg]
        ring,
      ih]

private noncomputable def pol (c : ℚ) : ℚ[X] :=
  X ^ 16 + C (8 * c) * X ^ 14 + C (32 * c ^ 2) * X ^ 12 + C (44 * c ^ 3) * X ^ 10 +
            C (382 * c ^ 4) * X ^ 8 +
          C (496 * c ^ 5) * X ^ 6 +
        C (656 * c ^ 6) * X ^ 4 -
      C (20 * c ^ 7) * X ^ 2 +
    C (c ^ 8)

private lemma evalPol {K : Type*} [Field K] [CharZero K] (c : ℚ) (x : K) :
    aeval x (pol c) = twist (c : K) x := by simp [pol, twist, aeval_def]

private lemma polOne : pol 1 = P first := by norm_num [pol, first, P, map_ofNat]; ring

private lemma polNeg : pol (-3) = P second := by
  norm_num [pol, second, P, map_ofNat]
  ring

private lemma basePoly :
    P octic =
      X ^ 8 + 8 * X ^ 7 + 32 * X ^ 6 + 44 * X ^ 5 + 382 * X ^ 4 + 496 * X ^ 3 +
            656 * X ^ 2 -
          20 * X +
        1 :=
  by norm_num [octic, P, map_ofNat]; ring

private noncomputable abbrev idx {K : Type*} [Field K] [NumberField K]
    (a : NumberField.RingOfIntegers K) : ℕ :=
  (Algebra.adjoin ℤ
      ({ a } : Set (NumberField.RingOfIntegers K))).toSubring.toAddSubgroup.index

private lemma indexCalc {K : Type*} [Field K] [NumberField K]
    (a : NumberField.RingOfIntegers K) (c : ℚ) (minp : minpoly ℚ (a : K) = pol c)
    (df : (NumberField.discr K).natAbs = 2 ^ 16 * 3 ^ 8 * 53 ^ 8)
    (compare :
      (minpoly ℚ (a : K)).discr = ((NumberField.discr K).natAbs : ℚ) * (idx a : ℚ) ^ 2)
    (which : c = 1 ∨ c = -3) :
    idx a = if c = 1 then 2 ^ 32 * 3 ^ 8 * 7549 ^ 2 else 2 ^ 32 * 3 ^ 68 * 7549 ^ 2 := by
  rw [minp, df] at compare; rcases which with rfl | rfl
  · rw [polOne, firstDisc] at compare; norm_num at compare ⊢
    have e : (idx a : ℚ) ^ 2 = 1605863953702066323456 ^ 2 := by linarith
    have z : (idx a : ℚ) = 1605863953702066323456 := by
      nlinarith [sq_nonneg ((idx a : ℚ) - 1605863953702066323456),
        Nat.cast_nonneg (α := ℚ) (idx a)]
    exact_mod_cast z
  · rw [polNeg, secondDisc] at compare; norm_num at compare ⊢
    have e : (idx a : ℚ) ^ 2 = 68074433029848759142439780710851263012313451462656 ^ 2 :=
      by linarith
    have z : (idx a : ℚ) = 68074433029848759142439780710851263012313451462656 := by
      nlinarith [sq_nonneg
          ((idx a : ℚ) - 68074433029848759142439780710851263012313451462656),
        Nat.cast_nonneg (α := ℚ) (idx a)]
    exact_mod_cast z

/-- **Power-order indices of two minimal sextadecic fields.**
Among fields of the group type 16T1506 take the two minimal fields and
their common discriminant $2^{16}3^8 53^8$ as inputs. The defining
equations are $f(X^2)$ and $f(-3X^2)$ where $f(X)=X^8+8X^7+32X^6+44X^5+382X^4+496X^3+656X^2-20X+1$.
Multiplying a root of the second equation by three gives an integral generator with monic polynomial
$(-3)^8 f(X^2/(-3))$.

For a monic polynomial of degree $n$ with roots $r_i$, pair the roots
of $X^2-c r_i$. The discriminant of their product is the untwisted
discriminant times $c^{n(2n-1)}$; the untwisted value is
$4^n(-1)^n f(0)\operatorname{disc}(f)^2$. In the example the octic
discriminant is $2^{32}3^{12}53^4 7549^2$. Use the discriminant–index
comparison for these integral generators. The exact power-order
indices are $2^{32}3^8 7549^2$ and $2^{32}3^{68}7549^2$, with ratio
$3^{60}$. Thus 7549 divides both indices but not the field discriminant.
This concerns these generators, not all possible power orders.

Source: J. W. Jones and D. P. Roberts, [Mixed degree number field computations](https://arxiv.org/pdf/1602.09119#page=11),
Corollary 3, p. 11. The two minimal fields and their discriminant are
taken from the classification; the polynomial discriminants and indices
are computed here. -/
public theorem power_order_indices_for_the_two_minimal_twisted_sextadecics :
    (∀ {K : Type*} [Field K] (c : K) (ys rs : List K),
        List.Forall₂ (fun y r => y ^ 2 = c * r) ys rs →
          let f : K[X] := (rs.map (fun r => X - C r)).prod
          let g : K[X] := (rs.map (fun r => X ^ 2 - C (c * r))).prod
          g.discr =
            c ^ (rs.length * (2 * rs.length - 1)) * 4 ^ rs.length * (-1) ^ rs.length *
                f.eval 0 *
              f.discr ^ 2) ∧
      let f : ℚ[X] :=
        X ^ 8 + 8 * X ^ 7 + 32 * X ^ 6 + 44 * X ^ 5 + 382 * X ^ 4 + 496 * X ^ 3 +
              656 * X ^ 2 -
            20 * X +
          1
      let g (c : ℚ) : ℚ[X] :=
        X ^ 16 + C (8 * c) * X ^ 14 + C (32 * c ^ 2) * X ^ 12 + C (44 * c ^ 3) * X ^ 10 +
                  C (382 * c ^ 4) * X ^ 8 +
                C (496 * c ^ 5) * X ^ 6 +
              C (656 * c ^ 6) * X ^ 4 -
            C (20 * c ^ 7) * X ^ 2 +
          C (c ^ 8)
      f.discr = 2 ^ 32 * 3 ^ 12 * 53 ^ 4 * 7549 ^ 2 ∧
        (g 1).discr = 2 ^ 16 * (f.discr) ^ 2 ∧
          (g (-3)).discr = (-3) ^ 120 * (g 1).discr ∧
            (∀ {K : Type*} [Field K] [CharZero K] (x : K),
                aeval (-3 * x ^ 2) f = 0 → aeval (3 * x) (g (-3)) = 0) ∧
              ∀ (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
                (a : NumberField.RingOfIntegers K) (b : NumberField.RingOfIntegers L),
                minpoly ℚ (a : K) = g 1 →
                  minpoly ℚ (b : L) = g (-3) →
                    (NumberField.discr K).natAbs = 2 ^ 16 * 3 ^ 8 * 53 ^ 8 →
                      (NumberField.discr L).natAbs = (NumberField.discr K).natAbs →
                        let u : ℕ :=
                          (Algebra.adjoin ℤ
                              ({ a } :
                                Set
                                  (NumberField.RingOfIntegers
                                    K))).toSubring.toAddSubgroup.index
                        let v : ℕ :=
                          (Algebra.adjoin ℤ
                              ({ b } :
                                Set
                                  (NumberField.RingOfIntegers
                                    L))).toSubring.toAddSubgroup.index
                        (minpoly ℚ (a : K)).discr =
                            ((NumberField.discr K).natAbs : ℚ) * (u : ℚ) ^ 2 →
                          (minpoly ℚ (b : L)).discr =
                              ((NumberField.discr L).natAbs : ℚ) * (v : ℚ) ^ 2 →
                            u = 2 ^ 32 * 3 ^ 8 * 7549 ^ 2 ∧
                              v = 2 ^ 32 * 3 ^ 68 * 7549 ^ 2 ∧
                                v = 3 ^ 60 * u ∧
                                  7549 ∣ u ∧
                                    7549 ∣ v ∧ ¬7549 ∣ (NumberField.discr K).natAbs := by
  constructor
  · intro K _ c ys rs h f g; have eq : g = rootsPoly (pairs ys) := (pairProduct c h).symm
    rw [eq]; exact pairedDiscriminant c h
  · intro f g; have f0 : f = P octic := basePoly.symm; have g0 : g 1 = P first := polOne
    have g1 : g (-3) = P second := polNeg; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [f0, octicDisc]; norm_num
    · rw [g0, firstDisc, f0, octicDisc]; norm_num
    · rw [g1, secondDisc, g0, firstDisc]; norm_num
    · intro K _ _ x hx; change aeval (3 * x) (pol (-3)) = 0
      rw [evalPol, show ((-3 : ℚ) : K) = -3 by
      norm_num]; apply scaleRoot
      change
        aeval (-3 * x ^ 2)
            (X ^ 8 + 8 * X ^ 7 + 32 * X ^ 6 + 44 * X ^ 5 + 382 * X ^ 4 + 496 * X ^ 3 +
                    656 * X ^ 2 -
                  20 * X +
                1 :
              ℚ[X]) =
          0 at hx
      simpa [value, aeval_def] using hx
    · intro K L _ _ _ _ a b ma mb d₁ d₂ u v cmp₁ cmp₂
      have ua : u = 2 ^ 32 * 3 ^ 8 * 7549 ^ 2 := by
        simpa only [ite_true] using indexCalc a 1 ma d₁ cmp₁ (Or.inl rfl)
      have vb : v = 2 ^ 32 * 3 ^ 68 * 7549 ^ 2 := by
        simpa only [show (-3 : ℚ) ≠ 1 by norm_num, ite_false] using
          indexCalc b (-3) mb (d₂.trans d₁) cmp₂ (Or.inr rfl)
      rw [ua, vb, d₁]; norm_num


end TwistedIndices
