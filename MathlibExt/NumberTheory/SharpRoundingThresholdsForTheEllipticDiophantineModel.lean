/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Sharp thresholds for addition and squaring in an approximate Diophantine model
-/

namespace DiophantineRounding
private abbrev close (y : ℕ → ℚ) :=
  ∀ j : ℕ, 0 < j → |y j - j| ≤ 1 / (10 * (j : ℚ))

private lemma sides {y : ℕ → ℚ} (h : close y) {j : ℕ} (hj : 0 < j) :
    -(1 / (10 * (j : ℚ))) ≤ y j - j ∧ y j - j ≤ 1 / (10 * (j : ℚ)) :=
  abs_le.mp (h _ hj)

private lemma dist {y : ℕ → ℚ} (h : close y) {j k : ℕ} (hk : 0 < k) (hj : k ≤ j) :
    |y j - j| ≤ 1 / (10 * (k : ℚ)) := by
  refine (h _ (hk.trans_le hj)).trans ?_
  apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.mul_le_mul_left 10 hj

private lemma addDiff {y : ℕ → ℚ} (h : close y) {m n q a b c : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (u : a ≤ m) (v : b ≤ n) (w : c ≤ q) :
    |(y m + y n - y q) - ((m : ℚ) + n - q)| ≤
      1 / (10 * (a : ℚ)) + 1 / (10 * (b : ℚ)) + 1 / (10 * (c : ℚ)) := by
  have x := abs_le.mp (dist h ha u); have z := abs_le.mp (dist h hb v)
  have r := abs_le.mp (dist h hc w); apply abs_le.mpr
  constructor <;> linarith [x.1, x.2, z.1, z.2, r.1, r.2]

private lemma addYes {y : ℕ → ℚ} (h : close y) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |y m + y n - y (m + n)| ≤ 1 / 4 := by
  have z :=
    addDiff h (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 2) hm hn
      (show 2 ≤ m + n by omega)
  push_cast at z; ring_nf at z ⊢; exact z

private lemma addGap {y : ℕ → ℚ} (h : close y) {m n q : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hq : 0 < q) (ne : m + n ≠ q) : 23 / 30 ≤ |y m + y n - y q| := by
  have single (j : ℕ) (p : 0 < j) : 23 / 30 ≤ |y j| := by
    have a := (abs_le.mp (dist h (by decide : 0 < 1) p)).1
    have b : (1 : ℚ) ≤ j := by exact_mod_cast p
    norm_num at a; linarith [le_abs_self (y j)]
  by_cases qm : q = m
  · subst q; simpa using single n hn
  by_cases qn : q = n
  · subst q; simpa using single m hm
  have err : |(y m + y n - y q) - ((m : ℚ) + n - q)| ≤ 7 / 30 := by
    by_cases bm : m = 1
    · subst m; by_cases bn : n = 1
      · subst n
        exact
          (addDiff h (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 3)
                (by decide) (by decide) (by omega)).trans
            (by norm_num)
      · exact
          (addDiff h (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 2)
                (by decide) (by omega) (by omega)).trans
            (by norm_num)
    · by_cases bn : n = 1
      · subst n
        exact
          (addDiff h (by decide : 0 < 2) (by decide : 0 < 1) (by decide : 0 < 2)
                (by omega) (by decide) (by omega)).trans
            (by norm_num)
      · exact
          (addDiff h (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1)
                (by omega) (by omega) hq).trans
            (by norm_num)
  have u := abs_le.mp err; rcases lt_or_gt_of_ne ne with l | l
  · have z : (m : ℚ) + n + 1 ≤ q := by exact_mod_cast l
    linarith [u.2, neg_le_abs (y m + y n - y q)]
  · have z : (q : ℚ) + 1 ≤ (m : ℚ) + n := by exact_mod_cast l
    linarith [u.1, le_abs_self (y m + y n - y q)]

private lemma mulDiff {y : ℕ → ℚ} (h : close y) {m : ℕ} (p : 0 < m) :
    |y m ^ 2 - (m : ℚ) ^ 2| ≤ 1 / 5 + (1 / (10 * (m : ℚ))) ^ 2 := by
  have z := sides h p; let d := y m - (m : ℚ); let e := 1 / (10 * (m : ℚ))
  have ne : (m : ℚ) ≠ 0 := by positivity
  have id : (m : ℚ) * e = 1 / 10 := by dsimp [e]; field_simp
  have lo : -e ≤ d := z.1; have hi : d ≤ e := z.2
  have a := mul_le_mul_of_nonneg_left lo (show 0 ≤ (m : ℚ) by positivity)
  have b := mul_le_mul_of_nonneg_left hi (show 0 ≤ (m : ℚ) by positivity)
  rw [show y m = d + (m : ℚ) by
  dsimp [d]; ring]
  change |(d + m) ^ 2 - (m : ℚ) ^ 2| ≤ 1 / 5 + e ^ 2; apply abs_le.mpr
  constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ e + d by linarith), sq_nonneg d,
      sq_nonneg e]

private lemma sqDeviation {y : ℕ → ℚ} (h : close y) {m : ℕ} (hm : 2 ≤ m) :
    |y m ^ 2 - (m : ℚ) ^ 2| ≤ 81 / 400 := by
  have p : 0 < m := by omega
  have t : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have e : 1 / (10 * (m : ℚ)) ≤ 1 / 20 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have non : 0 ≤ 1 / (10 * (m : ℚ)) := by positivity
  nlinarith [mulDiff h p,
    mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 1 / 20 + 1 / (10 * (m : ℚ)) by positivity)]

private lemma sqYes {y : ℕ → ℚ} (h : close y) {m : ℕ} (hm : 0 < m) :
    |y m ^ 2 - y (m ^ 2)| ≤ 91 / 400 := by
  by_cases z : m = 1
  · subst m; norm_num; have e := sides h (by decide : 0 < 1); norm_num at e
    apply abs_le.mpr
    constructor <;>
      nlinarith [mul_nonneg (show 0 ≤ 11 / 10 - y 1 by linarith [e.2])
          (show 0 ≤ 11 / 10 + y 1 by linarith [e.1]),
        sq_nonneg (y 1 - 1)]
  · have m2 : 2 ≤ m := by omega
    have n4 : 4 ≤ m ^ 2 := by nlinarith
    have a := abs_le.mp (sqDeviation h m2)
    have b := abs_le.mp (dist h (by decide : 0 < 4) n4); push_cast at b; apply abs_le.mpr
    constructor <;> linarith [a.1, a.2, b.1, b.2]

private lemma sqGap {y : ℕ → ℚ} (h : close y) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (ne : m ^ 2 ≠ q) : 37 / 50 ≤ |y m ^ 2 - y q| := by
  by_cases z : m = 1
  · subst m; have n : 2 ≤ q := by norm_num at ne; omega
    have a := sides h (by decide : 0 < 1)
    have b := abs_le.mp (dist h (by decide : 0 < 2) n)
    have n' : (2 : ℚ) ≤ q := by exact_mod_cast n
    norm_num at a b
    nlinarith [neg_le_abs (y 1 ^ 2 - y q),
      mul_nonneg (show 0 ≤ 11 / 10 - y 1 by linarith [a.2])
        (show 0 ≤ 11 / 10 + y 1 by linarith [a.1]),
      b.1]
  · have n : 2 ≤ m := by omega
    have a := abs_le.mp (sqDeviation h n)
    by_cases j : q = 1
    · subst q; have b := sides h (by decide : 0 < 1)
      have mm : (4 : ℚ) ≤ (m : ℚ) ^ 2 := by exact_mod_cast (show 4 ≤ m ^ 2 by nlinarith)
      norm_num at b; linarith [a.1, b.2, le_abs_self (y m ^ 2 - y 1)]
    · have b := abs_le.mp (dist h (by decide : 0 < 2) (show 2 ≤ q by omega))
      rcases lt_or_gt_of_ne ne with v | v
      · have l : (m : ℚ) ^ 2 + 1 ≤ q := by exact_mod_cast v
        linarith [a.2, b.1, neg_le_abs (y m ^ 2 - y q)]
      · have l : (q : ℚ) + 1 ≤ (m : ℚ) ^ 2 := by exact_mod_cast v
        linarith [a.1, b.2, le_abs_self (y m ^ 2 - y q)]

private def ends (i j : ℕ) (k : ℕ) : ℚ :=
  if k = i then k + 1 / (10 * (k : ℚ)) else if k = j then k - 1 / (10 * (k : ℚ)) else k

private lemma valid (i j : ℕ) : close (ends i j) := by
  intro k hk; have a : 0 ≤ 1 / (10 * (k : ℚ)) := by positivity
  unfold ends; split_ifs <;> simp

private abbrev addition (r : ℝ) :=
  ∀ (y : ℕ → ℚ),
    close y →
      ∀ m n q : ℕ, 0 < m → 0 < n → 0 < q → (((|y m + y n - y q| : ℚ) : ℝ) ≤ r ↔ m + n = q)

private abbrev square (r : ℝ) :=
  ∀ (y : ℕ → ℚ),
    close y → ∀ m q : ℕ, 0 < m → 0 < q → (((|y m ^ 2 - y q| : ℚ) : ℝ) ≤ r ↔ m ^ 2 = q)

private lemma addIff (r : ℝ) : addition r ↔ 1 / 4 ≤ r ∧ r < 23 / 30 := by
  constructor
  · intro h
    have a := (h _ (valid 1 2) 1 1 2 (by decide) (by decide) (by decide)).mpr rfl
    have b :=
      (h _ (valid 1 3) 1 1 3 (by decide) (by decide) (by decide)).not.mpr (by decide)
    norm_num [ends] at a b ⊢; exact ⟨a, b⟩
  · rintro ⟨lo, hi⟩ y h m n q p t s; constructor
    · intro le; by_contra ne; have v := addGap h p t s ne
      have w : (23 / 30 : ℝ) ≤ (|y m + y n - y q| : ℚ) := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr v
      linarith
    · rintro rfl
      exact
        le_trans
          (by
            simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
              (Rat.cast_le (K := ℝ)).mpr (addYes h p t) :
            ((|y m + y n - y (m + n)| : ℚ) : ℝ) ≤ 1 / 4)
          lo

private lemma sqIff (r : ℝ) : square r ↔ 91 / 400 ≤ r ∧ r < 37 / 50 := by
  constructor
  · intro h; have a := (h _ (valid 2 4) 2 4 (by decide) (by decide)).mpr rfl
    have b := (h _ (valid 1 2) 1 2 (by decide) (by decide)).not.mpr (by decide)
    norm_num [ends] at a b ⊢; exact ⟨a, b⟩
  · rintro ⟨lo, hi⟩ y h m q p s; constructor
    · intro le; by_contra ne; have v := sqGap h p s ne
      have w : (37 / 50 : ℝ) ≤ (|y m ^ 2 - y q| : ℚ) := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr v
      linarith
    · rintro rfl
      exact
        le_trans
          (by
            simpa only [Rat.cast_div, Rat.cast_ofNat] using
              (Rat.cast_le (K := ℝ)).mpr (sqYes h p) :
            ((|y m ^ 2 - y (m ^ 2)| : ℚ) : ℝ) ≤ 91 / 400)
          lo

/-- **Sharp thresholds for rounding an elliptic Diophantine model.**
For positive indices assume only that the rational coordinates satisfy
$|y_j-j|\le1/(10j)$. Testing $|y_m+y_n-y_q|\le R$ recovers $m+n=q$
for every admissible sequence exactly when $1/4\le R<23/30$. Testing
$|y_m^2-y_q|\le R$ recovers $m^2=q$ exactly when $91/400\le R<37/50$.
For addition the extreme true and false cases have indices $(1,1,2)$ and
$(1,1,3)$, respectively. For squaring they have indices $(2,4)$ and $(1,2)$.
These endpoints are sharp over the approximation intervals themselves.

Source: B. Poonen, [Hilbert’s Tenth Problem over rings of number-theoretic interest](https://math.mit.edu/~poonen/papers/aws2003.pdf#page=17),
Theorem 15.4, pp. 16–17. The model uses coordinates on $y^2=x^3+x+1$.
The intervals above refine the sufficient thresholds in the proof and do
not assert that elliptic coordinates attain every extreme perturbation. -/
public theorem sharp_rounding_thresholds_for_the_elliptic_diophantine_model :
    let admissible (y : ℕ → ℚ) := ∀ j : ℕ, 0 < j → |y j - j| ≤ 1 / (10 * (j : ℚ))
    ∀ r : ℝ,
      ((∀ y,
            admissible y →
              ∀ m n q : ℕ,
                0 < m → 0 < n → 0 < q → (((|y m + y n - y q| : ℚ) : ℝ) ≤ r ↔ m + n = q)) ↔
          1 / 4 ≤ r ∧ r < 23 / 30) ∧
        ((∀ y,
            admissible y →
              ∀ m q : ℕ, 0 < m → 0 < q → (((|y m ^ 2 - y q| : ℚ) : ℝ) ≤ r ↔ m ^ 2 = q)) ↔
          91 / 400 ≤ r ∧ r < 37 / 50) :=
  by intro _ r; exact ⟨addIff r, sqIff r⟩


end DiophantineRounding
