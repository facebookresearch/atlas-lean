/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # A positive finite quadratic form from least common multiples -/

namespace MetaMathlibExt
open Finset ArithmeticFunction
private def S (n : ℕ) :=
  Icc 1 n

private def Q (a : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ S n, ∑ j ∈ S n, a i * a j / (i.lcm j : ℕ)

private def row (a : ℕ → ℚ) (n d : ℕ) :=
  ∑ i ∈ S n, if d ∣ i then a i / i else 0

private theorem kernel {i j n : ℕ} (hi : i ∈ S n) (hj : j ∈ S n) :
    (∑ d ∈ S n, if d ∣ i ∧ d ∣ j then d.totient else 0) = i.gcd j := by
  rw [← sum_filter, ← Nat.sum_totient (i.gcd j)]; apply sum_congr _ (fun _ _ ↦ rfl); ext d
  obtain ⟨i0, ib⟩ := mem_Icc.mp hi; obtain ⟨j0, _⟩ := mem_Icc.mp hj
  constructor
  · intro h;
    exact
      Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd (mem_filter.mp h).2.1 (mem_filter.mp h).2.2,
          Nat.gcd_ne_zero_left (by omega : i ≠ 0)⟩
  · intro h; obtain ⟨l, r⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp h).1;
    exact
      mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos l i0, (Nat.le_of_dvd i0 l).trans ib⟩, l, r⟩

private theorem expand (a : ℕ → ℚ) (n : ℕ) :
    Q a n = ∑ d ∈ S n, (d.totient : ℚ) * (row a n d) ^ 2 := by
  let b (d i : ℕ) : ℚ := if d ∣ i then a i / i else 0
  have entry (i j : ℕ) (hi : i ∈ S n) (hj : j ∈ S n) :
    a i * a j / (i.lcm j : ℕ) = ∑ d ∈ S n, ((d.totient : ℚ) * b d i * b d j) := by
    have sum : (∑ d ∈ S n, if d ∣ i ∧ d ∣ j then (d.totient : ℚ) else 0) = i.gcd j := by
      exact_mod_cast kernel hi hj
    have e (d : ℕ) :
      ((d.totient : ℚ) * b d i * b d j) =
        (if d ∣ i ∧ d ∣ j then (d.totient : ℚ) else 0) * (a i / i * (a j / j)) :=
      by unfold b; split_ifs <;> simp_all; ring
    simp_rw [e]; rw [← sum_mul, sum];
    have eq : (i.gcd j : ℚ) * (i.lcm j : ℚ) = i * j := by exact_mod_cast Nat.gcd_mul_lcm i j
    have u : (i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hi).1)
    have v : (j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hj).1)
    have l : (i.lcm j : ℚ) ≠ 0 := by
      intro h; rw [h, mul_zero] at eq
      exact (mul_ne_zero u v) eq.symm
    field_simp [u, v, l]; linear_combination -(a i * a j) * eq
  have triple (d : ℕ) :
    (∑ i ∈ S n, ∑ j ∈ S n, (d.totient : ℚ) * b d i * b d j) =
      (d.totient : ℚ) * (row a n d) ^ 2 := by
    change _ = (d.totient : ℚ) * ((∑ i ∈ S n, b d i) ^ 2)
    simp only [pow_two, ← mul_assoc, sum_mul, mul_sum]; rw [sum_comm]
  unfold Q;
  calc
    _ = ∑ i ∈ S n, ∑ j ∈ S n, ∑ d ∈ S n, (d.totient : ℚ) * b d i * b d j :=
      sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ entry i j hi hj
    _ = ∑ d ∈ S n, ∑ i ∈ S n, ∑ j ∈ S n, (d.totient : ℚ) * b d i * b d j := by
      apply Eq.trans _ (sum_comm (s := S n) (t := S n)); apply sum_congr rfl; intro i _;
      rw [sum_comm]
    _ = _ := sum_congr rfl fun d _ ↦ triple d

private theorem definite (a : ℕ → ℚ) (n : ℕ) (nz : ∃ i ∈ S n, a i ≠ 0) : 0 < Q a n := by
  let T := (S n).filter fun i ↦ a i ≠ 0
  have ex : T.Nonempty := by obtain ⟨i, h, e⟩ := nz; exact ⟨i, mem_filter.mpr ⟨h, e⟩⟩
  let m := T.max' ex; obtain ⟨hm, am⟩ := mem_filter.mp (T.max'_mem ex);
  have pos := (mem_Icc.mp hm).1
  have e : row a n m = a m / m := by
    unfold row; rw [sum_eq_single m, ite_eq_left (dvd_refl _)]
    · intro j hj ne; split_ifs with dv
      · have z : a j = 0 := by
          by_contra z; have le := T.le_max' _ (mem_filter.mpr ⟨hj, z⟩)
          have := Nat.le_of_dvd (mem_Icc.mp hj).1 dv; exact ne (le_antisymm le this)
        simp [z]
      · rfl
    · exact fun h ↦ False.elim (h hm)
  rw [expand]; apply sum_pos'; · intro d _; positivity
  · refine ⟨m, hm, ?_⟩; rw [e]; apply mul_pos (by
    exact_mod_cast Nat.totient_pos.mpr pos)
    exact sq_pos_of_ne_zero (div_ne_zero am (by exact_mod_cast (show m ≠ 0 by omega)))

private def pref {R : Type} [AddCommMonoid R] (f : ℕ → R) (x : ℕ) :=
  ∑ d ∈ Icc 1 x, f d

private def go {R : Type} [Add R] (f : ℕ → R) (x : ℕ) (v : R) : ℕ → List R
  | 0 => []
  | k + 1 => v :: go f (x + 1) (v + f (x + 1)) k

private theorem walk {R : Type} [AddCommMonoid R] (f : ℕ → R) (x k : ℕ) :
    go f x (pref f x) k = (List.range' x k).map (pref f) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [go, List.range'_succ, List.map_cons,
      show pref f x + f (x + 1) = pref f (x + 1) from (sum_Icc_succ_top (by omega) f).symm,
      ih]

private def cache {R : Type} [AddCommMonoid R] (f : ℕ → R) (bound : ℕ) :=
  (go f 0 0 (bound + 1)).toArray

private theorem atCache {R : Type} [AddCommMonoid R] (f : ℕ → R) {b n : ℕ} (hn : n ≤ b) :
    (cache f b)[n]?.getD 0 = pref f n := by
  have eq : pref f 0 = 0 := by simp [pref]
  unfold cache; rw [← eq, walk];
  simp [List.getElem?_map, List.getElem?_range' (by omega : n < b + 1)]

private def U (n : ℕ) : ℚ :=
  moebius n

private def delt (k : ℕ) : ℚ :=
  let b (j : ℕ) := U j * U k / (j.lcm k : ℕ);
  b k + 2 * ∑ j ∈ S (k - 1), b j

private theorem diff (n : ℕ) : Q U (n + 1) = Q U n + delt (n + 1) := by
  let g (i j : ℕ) : ℚ := U i * U j / (i.lcm j : ℕ)
  have sym (i j : ℕ) : g i j = g j i := by
    simp only [g, Nat.lcm_comm i j, mul_comm (U i) (U j)]
  change
    (∑ i ∈ Icc 1 (n + 1), ∑ j ∈ Icc 1 (n + 1), g i j) =
      (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, g i j) +
        (g (n + 1) (n + 1) + 2 * ∑ j ∈ Icc 1 n, g j (n + 1))
  simp only [sum_Icc_succ_top (show 1 ≤ n + 1 by omega), sum_add_distrib];
  simp_rw [sym (n + 1)]; ring

private theorem eqp (n : ℕ) : Q U n = pref delt n := by
  induction n with
  | zero => simp [Q, S, pref]
  | succ n ih => rw [diff, ih]; exact (sum_Icc_succ_top (by omega) _).symm

private def val (n : ℕ) :=
  (cache delt 120)[n]?.getD 0

private theorem valEq {n : ℕ} (hn : n ≤ 120) : val n = Q U n :=
  (atCache _ hn).trans (eqp _).symm

private def ends : Fin 6 → ℕ :=
  ![2, 3, 5, 10, 20, 30]

private def results : Fin 6 → ℚ :=
  ![1 / 2, 1 / 2, 19 / 30, 79 / 210, 128761 / 255255, 2814706459 / 6469693230]

private theorem num :
    (∀ n ∈ Icc 2 120,
        79 / 210 ≤ val n ∧
          val n ≤ 19 / 30 ∧ (val n = 79 / 210 ↔ n = 10) ∧ (val n = 19 / 30 ↔ n = 5)) ∧
      (∀ i : Fin 6, val (ends i) = results i) ∧
        (((Icc 2 120).filter (fun n ↦ val (n - 1) < val n)).card,
            ((Icc 2 120).filter (fun n ↦ val (n - 1) = val n)).card,
            ((Icc 2 120).filter (fun n ↦ val n < val (n - 1))).card) =
          (37, 46, 36) :=
  by decide +kernel

private theorem steps (r : ℚ → ℚ → Prop) [DecidableRel r] :
    (Icc 2 120).filter (fun n ↦ r (Q U (n - 1)) (Q U n)) =
      (Icc 2 120).filter (fun n ↦ r (val (n - 1)) (val n)) := by
  apply filter_congr; intro n hn; have h := (mem_Icc.mp hn).2
  rw [valEq h, valEq (by omega : n - 1 ≤ 120)]

/-- **Totient squares for the finite Möbius lcm energy**

For rational coefficients $a_i$ and $1\le i,j\le N$, the energy
$E=\sum_{i,j}a_i a_j/\operatorname{lcm}(i,j)$ equals
$\sum_{d=1}^N\varphi(d)(\sum_{d\mid i,\ i\le N}a_i/i)^2$. It is positive when any
coefficient is nonzero: the largest such index contributes a positive square.
For $a_i=\mu(i)$ and $2\le N\le120$ the minimum is $79/210$ only at 10 and the maximum
is $19/30$ only at 5. The energies at $2,3,5,10,20,30$ are $1/2,1/2,19/30,79/210,$
$128761/255255,2814706459/6469693230$. Of the 119 increments from $N=1$ to 120,
37 are positive, 46 zero and 36 negative. These extrema concern this finite range.

Source: Olivier Ramaré, [A Moebius sum](https://arxiv.org/pdf/2308.07632#page=1),
(1) and Theorem 1.1, p. 1, and the difference after (11), p. 11. The finite identity
and comparisons do not require an estimate for the infinite series. -/
public theorem totient_squares_for_the_finite_moebius_lcm_energy :
    let e (a : ℕ → ℚ) (n : ℕ) := ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, a i * a j / (i.lcm j : ℕ)
    let t (n : ℕ) := e (fun k ↦ (moebius k : ℚ)) n
    (∀ (a : ℕ → ℚ) (n : ℕ),
        e a n =
          ∑ d ∈ Icc 1 n,
            (d.totient : ℚ) * (∑ i ∈ Icc 1 n, if d ∣ i then a i / i else 0) ^ 2) ∧
      (∀ (a : ℕ → ℚ) (n : ℕ), (∃ i ∈ Icc 1 n, a i ≠ 0) → 0 < e a n) ∧
        (∀ n ∈ Icc 2 120,
            79 / 210 ≤ t n ∧
              t n ≤ 19 / 30 ∧ (t n = 79 / 210 ↔ n = 10) ∧ (t n = 19 / 30 ↔ n = 5)) ∧
          (∀ i : Fin 6,
              t (![2, 3, 5, 10, 20, 30] i) =
                ![1 / 2, 1 / 2, 19 / 30, 79 / 210, 128761 / 255255, 2814706459 / 6469693230]
                  i) ∧
            (((Icc 2 120).filter (fun n ↦ t (n - 1) < t n)).card,
                ((Icc 2 120).filter (fun n ↦ t (n - 1) = t n)).card,
                ((Icc 2 120).filter (fun n ↦ t n < t (n - 1))).card) =
              (37, 46, 36) := by
  intro e t; refine ⟨expand, definite, ?_, ?_, ?_⟩
  · intro n hn; have h := num.1 n hn; rw [valEq (mem_Icc.mp hn).2] at h; exact h
  · intro i; have hn : ends i ≤ 120 := (by
    decide +kernel : ∀ j : Fin 6, ends j ≤ 120) i
    exact (valEq hn).symm.trans (num.2.1 i)
  · have same (r : ℚ → ℚ → Prop) [DecidableRel r] :
      ((Icc 2 120).filter (fun n ↦ r (t (n - 1)) (t n))).card =
        ((Icc 2 120).filter (fun n ↦ r (val (n - 1)) (val n))).card :=
      congrArg Finset.card (steps r)
    exact
      (congrArg₂ Prod.mk (same (· < ·))
            (congrArg₂ Prod.mk (same (· = ·)) (same (· > ·)))).trans
        num.2.2

end MetaMathlibExt
