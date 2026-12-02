/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.GeneralizedHyperFibonacci
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eventual positivity of hyper-Fibonacci Toeplitz determinants

Write `x > p` and `|y| < 1` for the roots of the base recurrence. From the right,
weighted column differences `E - p` lower the hyper-order. From the top, apply `E - x`
first (to kill the dominant root), then `E - p`. The two unitriangular changes of basis
preserve the determinant. The top-left entry becomes the base sequence at a shift;
all other diagonal entries come from `(E - x)` at order one. Below the diagonal only
the decaying root remains. Above it, a geometric bound allows polynomial growth at `p`.

Positive row and column scalings make this matrix converge to a positive diagonal matrix:
a factor `z` just greater than one absorbs the above-diagonal growth without losing
below-diagonal decay. Continuity of the determinant then gives the strict inequality.
-/

noncomputable section

namespace MetaMathlibExt
namespace HyperFibonacciToeplitz

open Filter Matrix Finset
open scoped Topology

/-- Apply the weighted differences `E - d 0, …, E - d (k - 1)`, where `E` is the shift. -/
private def diff (d : ℕ → ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | k + 1, n => diff d f k (n + 1) - d k * diff d f k n

private lemma diff_congr (d : ℕ → ℝ) (f g : ℕ → ℝ) (k n : ℕ)
    (h : ∀ t ≤ k, f (n + t) = g (n + t)) : diff d f k n = diff d g k n := by
  induction k generalizing n with
  | zero => simpa [diff] using h 0 le_rfl
  | succ k ih =>
    rw [diff, diff, ih (n + 1) (fun t ht => by
      simpa only [Nat.add_right_comm n 1 t, Nat.add_assoc] using h (t + 1) (by omega)),
      ih n (fun t ht => h t (by omega))]

private lemma diff_sum {ι : Type*} (s : Finset ι) (d : ℕ → ℝ) (f : ι → ℕ → ℝ)
    (a : ι → ℝ) (k n : ℕ) :
    diff d (fun t => ∑ j ∈ s, f j t * a j) k n = ∑ j ∈ s, diff d (f j) k n * a j := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [diff, ih, mul_sum, ← sum_sub_distrib, sub_mul, mul_assoc]

private lemma diff_delta (d : ℕ → ℝ) (j k n : ℕ) (h : n + k ≤ j) :
    diff d (fun t => if t = j then 1 else 0) k n = if n + k = j then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [diff]
  | succ k ih =>
    have hn : n + k < j := by omega
    rw [diff, ih (n + 1) (by omega), ih n hn.le, ite_eq_right hn.ne]
    simp [Nat.add_right_comm n 1 k, Nat.add_assoc]

private def differenceMatrix (d : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => diff d (fun t => if t = j.val then 1 else 0) i 0

private lemma det_differenceMatrix (d : ℕ → ℝ) (m : ℕ) : (differenceMatrix d m).det = 1 := by
  have h (i j : Fin m) (hij : i ≤ j) : differenceMatrix d m i j = if i = j then 1 else 0 := by
    simpa [differenceMatrix, Fin.ext_iff] using diff_delta d j i 0 (by simpa using hij)
  rw [det_of_isLowerTriangular]
  · simp [h _ _ le_rfl]
  · intro i j hij
    change i < j at hij
    simp [h _ _ hij.le, hij.ne]

private lemma apply_differenceMatrix (d : ℕ → ℝ) (m : ℕ) (f : ℕ → ℝ) (i : Fin m) :
    ∑ j : Fin m, differenceMatrix d m i j * f j = diff d f i 0 := by
  change ∑ j : Fin m, diff d (fun t => if t = j.val then 1 else 0) i 0 * f j = _
  rw [← diff_sum]
  apply diff_congr
  intro t ht
  have ht' : t < m := lt_of_le_of_lt ht i.isLt
  simp only [zero_add, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single (⟨t, ht'⟩ : Fin m)]
  · simp
  · intro j _ hj
    simp [show t ≠ j.val from fun e => hj (Fin.ext e.symm)]
  · simp

private lemma diff_shift (d : ℕ → ℝ) (f : ℕ → ℝ) (s k n : ℕ) :
    diff d (fun t => f (s + t)) k n = diff d f k (s + n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diff, ih, Nat.add_assoc]

-- Taking differences from the top on rows and from the right on columns preserves
-- the determinant: the coefficient matrices are unitriangular in opposite orders.
private lemma det_differences (u v : ℕ → ℝ) (f : ℕ → ℝ) (r n : ℕ) :
    (of fun i j : Fin (r + 1) => diff v (diff u f i) j.rev n).det =
      (of fun i j : Fin (r + 1) => f (n + i + j.rev)).det := by
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := of fun i j => f (n + i + j.rev)
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := of fun i j => diff u f i (n + j.rev)
  let C := (differenceMatrix v (r + 1)).submatrix Fin.revPerm Fin.revPerm
  have hB : differenceMatrix u _ * A = B := by
    ext i j
    change (∑ k : Fin (r + 1), differenceMatrix u _ i k * f (n + k + j.rev)) = _
    have e := apply_differenceMatrix u _ (fun t => f ((n + j.rev.val) + t)) i
    rw [diff_shift] at e
    simpa only [B, of_apply, Nat.add_zero, Nat.add_right_comm n j.rev.val] using e
  have hC : B * C.transpose = of fun i j : Fin (r + 1) => diff v (diff u f i) j.rev n := by
    ext i j
    change (∑ k : Fin (r + 1), B i k * C j k) = _
    rw [← Equiv.sum_comp Fin.revPerm (fun k => B i k * C j k)]
    change (∑ k : Fin (r + 1), diff u f i (n + k.rev.rev.val) *
      differenceMatrix v _ j.rev k.rev.rev) = _
    simp only [Fin.rev_rev]
    simpa only [of_apply, mul_comm, diff_shift, Nat.add_zero] using
      apply_differenceMatrix v _ (fun t => diff u f i (n + t)) j.rev
  change _ = A.det
  rw [← hC, det_mul, det_transpose, show C.det = 1 by
    rw [show C = _ from rfl, det_submatrix_equiv_self, det_differenceMatrix], ← hB,
    det_mul, det_differenceMatrix, one_mul, mul_one]

private def BoundedBy (f : ℕ → ℝ) (q : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C * q ^ n

private lemma bounded_shift {f : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (h : BoundedBy f q) (s : ℕ) :
    BoundedBy (fun n => f (n + s)) q := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C * q ^ s, by positivity, fun n => ?_⟩
  simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hf (n + s)

private lemma bounded_lim {f : ℕ → ℝ} {q s : ℝ} (hq : 0 ≤ q) (hs : q < s)
    (h : BoundedBy f q) : Tendsto (fun n => f n / s ^ n) atTop (𝓝 0) := by
  obtain ⟨C, _, hf⟩ := h
  have hs' : 0 < s := hq.trans_lt hs
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq hs'.le)
    ((div_lt_one hs').2 hs)
  apply squeeze_zero_norm (a := fun n => C * (q / s) ^ n)
  · intro n
    simpa [Real.norm_eq_abs, abs_div, abs_of_pos hs', div_pow, mul_div_assoc] using
      div_le_div_of_nonneg_right (hf n) (pow_pos hs' n).le
  · simpa using ht.const_mul C

-- A weighted partial sum of a sequence of growth O(q^n) has the same bound if p < q.
private lemma bounded_recurrence {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    {f g : ℕ → ℝ} (rec : ∀ n, f (n + 1) = p * f n + g (n + 1))
    (hg : BoundedBy g q) : BoundedBy f q := by
  obtain ⟨K, hK, hg⟩ := hg
  let C := |f 0| + K * q / (q - p)
  have hd : 0 < q - p := sub_pos.mpr hpq
  have hq := hp.trans_lt hpq
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hle : K * q ≤ C * (q - p) := by
    dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    linarith [mul_nonneg (abs_nonneg (f 0)) hd.le]
  refine ⟨C, hC, fun n => ?_⟩
  induction n with
  | zero => simp [C, div_nonneg (mul_nonneg hK hq.le) hd.le]
  | succ n ih =>
    calc |f (n + 1)| ≤ |p * f n| + |g (n + 1)| := rec n ▸ abs_add_le ..
         _ ≤ p * (C * q ^ n) + K * q ^ (n + 1) := by
           rw [abs_mul, abs_of_nonneg hp]; gcongr; exact hg _
         _ ≤ C * q ^ (n + 1) := by
           rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hle (pow_nonneg hq.le n)]

private noncomputable abbrev seqH (p a b : ℤ) (r n : ℕ) : ℝ :=
  generalizedHyperFibonacci p a b r n

private lemma seqH_step (p a b : ℤ) (r n : ℕ) :
    seqH p a b (r + 1) (n + 1) = p * seqH p a b (r + 1) n + seqH p a b r (n + 1) := by
  exact_mod_cast generalizedHyperFibonacci_succ_succ p a b r n

private lemma base_step (p a b : ℤ) (n : ℕ) : seqH p a b 0 (n + 2) =
    p * seqH p a b 0 (n + 1) + seqH p a b 0 n := by
  exact_mod_cast (rfl : generalizedPFibonacci p a b (n + 2) = _)

private lemma roots (p : ℝ) (hp : 1 ≤ p) : ∃ x y : ℝ, p < x ∧ y < 0 ∧ |y| < 1 ∧
    x + y = p ∧ x * y = -1 := by
  let s := Real.sqrt (p ^ 2 + 4)
  have hs : s ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hps : p < s := by nlinarith
  refine ⟨(p + s) / 2, (p - s) / 2, by linarith, by linarith, ?_, by ring, by nlinarith⟩
  rw [abs_of_neg (by linarith : (p - s) / 2 < 0)]
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ s - (p + 2) by linarith) (show 0 ≤ s + (p + 2) by linarith)]

private lemma binet (p a b : ℤ) {x y : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 0 < x) (hy : y < 0) (hs : x + y = p) (hm : x * y = -1) :
    ∃ A B : ℝ, 0 < A ∧ ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n := by
  let A := ((b : ℝ) - a * y) / (x - y)
  have he : A * (x - y) = (b : ℝ) - a * y := div_mul_cancel₀ _ (by linarith)
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨A, a - A, div_pos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha' hy.le])
    (by linarith), fun n => ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => change (a : ℝ) = _; ring
  | one => change (b : ℝ) = _; nlinarith
  | more n ih₀ ih₁ =>
    rw [base_step, ih₀, ih₁, ← hs]
    simp only [pow_succ]
    linear_combination (A * x ^ n + (a - A) * y ^ n) * hm

private lemma order_one (p a b : ℤ) (n : ℕ) : seqH p a b 1 n =
    seqH p a b 0 (n + 2) - b * (p : ℝ) ^ (n + 1) := by
  induction n with
  | zero =>
    have hz : seqH p a b 1 0 = a := by exact_mod_cast (generalizedHyperFibonacci_zero_one p a b 1).1
    rw [hz, base_step]; change (a : ℝ) = p * b + a - b * (p : ℝ) ^ (0 + 1); ring
  | succ n ih => rw [seqH_step, ih, base_step p a b (n + 1)]; ring

private def residual (x : ℝ) (f : ℕ → ℝ) (n : ℕ) := f (n + 1) - x * f n

private lemma residual_base (p a b : ℤ) {x y A B : ℝ}
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (n : ℕ) :
    residual x (seqH p a b 0) n = B * (y - x) * y ^ n := by
  simp only [residual, h, pow_succ]; ring

private lemma residual_order_one (p a b : ℤ) {x y A B : ℝ}
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (n : ℕ) :
    residual x (seqH p a b 1) n = B * (y - x) * y ^ (n + 2) +
      b * (p : ℝ) * (x - p) * (p : ℝ) ^ n := by
  simp only [residual, order_one, h, pow_succ]; ring

private lemma bounded_binet (p a b : ℤ) {x y A B q : ℝ} (hx : |x| ≤ q) (hy : |y| ≤ q)
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) : BoundedBy (seqH p a b 0) q := by
  refine ⟨|A| + |B|, by positivity, fun n => ?_⟩
  rw [h, add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_pow] <;> gcongr

private lemma bounded_orders (p a b : ℤ) {q : ℝ} (hp : 0 ≤ (p : ℝ)) (hpq : p < q)
    (h : BoundedBy (seqH p a b 0) q) (r : ℕ) : BoundedBy (seqH p a b r) q := by
  induction r with
  | zero => exact h
  | succ r ih => exact bounded_recurrence hp hpq (seqH_step p a b r) ih

private lemma bounded_residuals (p a b : ℤ) (x : ℝ) {q : ℝ} (hp : 0 ≤ (p : ℝ))
    (hpq : p < q) (h : BoundedBy (residual x (seqH p a b 0)) q) (r : ℕ) :
    BoundedBy (residual x (seqH p a b r)) q := by
  induction r with
  | zero => exact h
  | succ r ih =>
    apply bounded_recurrence hp hpq (g := residual x (seqH p a b r)) _ ih
    intro n
    simp only [residual]
    linear_combination seqH_step p a b r (n + 1) - x * seqH_step p a b r n

private lemma bounded_geo {c y q : ℝ} (h : |y| ≤ q) : BoundedBy (fun n => c * y ^ n) q := by
  refine ⟨|c|, abs_nonneg _, fun n => ?_⟩
  rw [abs_mul, abs_pow]; gcongr

private lemma geo_lim {y s c : ℝ} (hs : |y| < s) :
    Tendsto (fun n => c * y ^ n / s ^ n) atTop (𝓝 0) :=
  bounded_lim (abs_nonneg y) hs (bounded_geo le_rfl)

private abbrev weighted (p : ℝ) := diff (fun _ => p)

private lemma weighted_succ (p : ℝ) (f : ℕ → ℝ) (k n : ℕ) :
    weighted p f (k + 1) n = residual p (weighted p f k) n := rfl

private lemma weighted_shift (p : ℝ) (f : ℕ → ℝ) (k s n : ℕ) :
    weighted p (fun t => f (t + s)) k n = weighted p f k (n + s) := by
  simpa only [Nat.add_comm _ s] using diff_shift (fun _ => p) f s k n

private lemma mixed_succ (p x : ℝ) (f : ℕ → ℝ) (i n : ℕ) :
    diff (fun k => if k = 0 then x else p) f (i + 1) n = weighted p (residual x f) i n := by
  induction i generalizing n with
  | zero => simp [diff, residual]
  | succ i ih =>
    rw [diff, ih, ih]; rfl

private lemma weighted_add (p : ℝ) (f : ℕ → ℝ) (i k n : ℕ) :
    weighted p (weighted p f i) k n = weighted p f (i + k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diff, ih, Nat.add_succ]

private lemma lower_orders (p a b : ℤ) (r k n : ℕ) :
    weighted p (seqH p a b (r + k)) k n = seqH p a b r (n + k) := by
  induction k generalizing r n with
  | zero => rfl
  | succ k ih =>
    rw [show r + (k + 1) = r + 1 + k by omega, weighted_succ, residual,
      ih (r + 1) (n + 1), ih (r + 1) n, Nat.add_right_comm n 1 k, seqH_step]
    simp only [add_sub_cancel_left, Nat.add_assoc]

private lemma weighted_residual (p x : ℝ) (f : ℕ → ℝ) (k n : ℕ) :
    weighted p (residual x f) k n = residual x (weighted p f k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [weighted_succ, residual, ih]; ring

private lemma lower_residual (p a b : ℤ) (x : ℝ) (r k n : ℕ) :
    weighted p (residual x (seqH p a b (r + k))) k n = residual x (seqH p a b r) (n + k) := by
  rw [weighted_residual]; simp only [residual, lower_orders, Nat.add_right_comm n 1 k]

private lemma weighted_geo (p y c : ℝ) (k n : ℕ) :
    weighted p (fun t => c * y ^ t) k n = (y - p) ^ k * c * y ^ n := by
  induction k generalizing n with
  | zero => simp [diff]
  | succ k ih => rw [weighted_succ, residual, ih, ih, pow_succ, pow_succ]; ring

private abbrev entry (p a b : ℤ) (x : ℝ) (r i j n : ℕ) : ℝ :=
  weighted p (diff (fun k => if k = 0 then x else p) (seqH p a b r) i) (r - j) n

private lemma top_entry (p a b : ℤ) (x : ℝ) {r j : ℕ} (hj : j ≤ r) (n : ℕ) :
    entry p a b x r 0 j n = seqH p a b j (n + (r - j)) := by
  change weighted p (seqH p a b r) (r - j) n = _
  simpa only [Nat.add_sub_of_le hj] using lower_orders p a b j (r - j) n

private lemma other_entry (p a b : ℤ) (x : ℝ) (r i j n : ℕ) : entry p a b x r (i + 1) j n =
    weighted p (residual x (seqH p a b r)) (i + (r - j)) n := by
  change weighted p (diff _ _ (i + 1)) _ n = _
  rw [funext (mixed_succ (p : ℝ) x (seqH p a b r) i), weighted_add]

private lemma shallow_entry (p a b : ℤ) (x : ℝ) {r i j : ℕ} (hj : j ≤ r) (h : i < j)
    (n : ℕ) : entry p a b x r (i + 1) j n =
      residual x (seqH p a b (j - i)) (n + (i + (r - j))) := by
  rw [other_entry]
  simpa only [show j - i + (i + (r - j)) = r by omega] using
    lower_residual p a b x (j - i) (i + (r - j)) n

private lemma deep_entry (p a b : ℤ) {x y A B : ℝ}
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) {r i j : ℕ}
    (hj : j ≤ r) (hi : j ≤ i) (n : ℕ) : entry p a b x r (i + 1) j n =
      ((y - p) ^ (i - j) * (B * (y - x) * y ^ r)) * y ^ n := by
  rw [other_entry, show i + (r - j) = r + (i - j) by omega, ← weighted_add]
  have e : weighted p (residual x (seqH p a b r)) r = fun t => (B * (y - x) * y ^ r) * y ^ t := by
    funext t
    have he := lower_residual p a b x 0 r t
    rw [Nat.zero_add] at he
    rw [he, residual_base p a b h, pow_add]; ring
  rw [e, weighted_geo]

private lemma tilt {y p : ℝ} (h : |y| < p) (r : ℕ) : ∃ z : ℝ, 1 < z ∧ |y| * z ^ r < p := by
  have hc : Continuous (fun z : ℝ => |y| * z ^ r) := by fun_prop
  have he : ∀ᶠ z in 𝓝 (1 : ℝ), |y| * z ^ r < p :=
    hc.continuousAt.eventually_lt_const (by simpa using h)
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hz : ∀ᶠ z in 𝓝[>] (1 : ℝ), 1 < z := self_mem_nhdsWithin
  exact (hz.and he').exists

private abbrev speed (p x z : ℝ) (i j : ℕ) := (if i = 0 then x else p) * z ^ j / z ^ i

private lemma speed_above {p x z : ℝ} (hp : 0 < p) (hx : p < x) (hz : 1 < z)
    {i j : ℕ} (h : i < j) : (if i = 0 then x else p) < speed p x z i j := by
  have hbase : 0 < (if i = 0 then x else p) := by split <;> linarith
  apply (lt_div_iff₀ (pow_pos (by linarith : 0 < z) i)).2
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hz h) hbase

private lemma speed_below {p y z : ℝ} (hz : 1 < z) {r i j : ℕ}
    (h : |y| * z ^ r < p) (hi : i + 1 ≤ r) : |y| < speed p 0 z (i + 1) j := by
  have hz' : 0 < z := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz.le hi) (abs_nonneg y)
  have hp : 0 < p := lt_of_le_of_lt (mul_nonneg (abs_nonneg y) (pow_nonneg hz'.le r)) h
  exact (lt_div_iff₀ (pow_pos hz' _)).2 <| h₁.trans_lt (h.trans_le
    (le_mul_of_one_le_right hp.le (one_le_pow₀ hz.le)))

private abbrev diagonalValue (p b : ℤ) (x A : ℝ) (r i : ℕ) : ℝ :=
  if i = 0 then A * x ^ r else b * (p : ℝ) * (x - p) * (p : ℝ) ^ (r - 1)

private lemma entry_limit (p a b : ℤ) {x y A B z : ℝ} (hp : 0 < (p : ℝ)) (hx : p < x)
    (hz : 1 < z) (r : ℕ) (hy : |y| < p) (ht : |y| * z ^ r < p)
    (h : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n) (i j : ℕ) (hi : i ≤ r) (hj : j ≤ r) :
    Tendsto (fun n => entry p a b x r i j n / (speed p x z i j) ^ n) atTop
      (𝓝 (if i = j then diagonalValue p b x A r i else 0)) := by
  have hz' : 0 < z := by linarith
  have hx' := hp.trans hx
  cases i with
  | zero =>
    simp only [top_entry p a b x hj]
    cases j with
    | zero =>
      simp only [speed, diagonalValue, ite_true, pow_zero, mul_one, div_one, Nat.sub_zero]
      have e (n : ℕ) : seqH p a b 0 (n + r) / x ^ n =
          A * x ^ r + (B * y ^ r) * y ^ n / x ^ n := by
        rw [h, pow_add, pow_add]; field_simp
      simp only [e]
      simpa using (geo_lim (c := B * y ^ r) (hy.trans hx)).const_add (A * x ^ r)
    | succ j =>
      simp only [Nat.zero_ne_add_one, ite_false]
      have hs : x < speed p x z 0 (j + 1) := speed_above hp hx hz (Nat.zero_lt_succ j)
      apply bounded_lim hx'.le hs
      apply bounded_shift hx'.le
      apply bounded_orders p a b hp.le hx
      exact bounded_binet p a b (le_of_eq (abs_of_pos hx')) (hy.trans hx).le h
  | succ i =>
    by_cases hij : j ≤ i
    · simp only [deep_entry p a b h hj hij, show i + 1 ≠ j by omega, ite_false]
      apply geo_lim
      exact speed_below hz ht hi
    · have hlt : i < j := by omega
      simp only [shallow_entry p a b x hj hlt]
      by_cases heq : i + 1 = j
      · subst j
        have hs : speed p x z (i + 1) (i + 1) = p := by simp [speed, hz'.ne']
        simp only [hs, ite_true, diagonalValue, Nat.succ_ne_zero, ite_false,
          show i + 1 - i = 1 by omega, show i + (r - (i + 1)) = r - 1 by omega]
        let c := (b : ℝ) * p * (x - p)
        have e (n : ℕ) : residual x (seqH p a b 1) (n + (r - 1)) / (p : ℝ) ^ n =
            (B * (y - x) * y ^ (r - 1 + 2)) * y ^ n / (p : ℝ) ^ n + c * (p : ℝ) ^ (r - 1) := by
          rw [residual_order_one p a b h, Nat.add_assoc, pow_add, pow_add]; dsimp [c]
          field_simp; ring
        simp only [e]
        simpa [c] using (geo_lim (c := B * (y - x) * y ^ (r - 1 + 2)) hy).add_const
          (c * (p : ℝ) ^ (r - 1))
      · simp only [heq, ite_false]
        have hs : (p : ℝ) < speed p x z (i + 1) j := speed_above hp hx hz (show i + 1 < j by omega)
        obtain ⟨q, hpq, hqs⟩ := exists_between hs
        apply bounded_lim (hp.trans hpq).le hqs
        apply bounded_shift (hp.trans hpq).le
        apply bounded_residuals p a b x hp.le hpq
        rw [funext (residual_base p a b h)]
        exact bounded_geo (hy.trans hpq).le

private lemma det_pos_of_scaled {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin m → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j)
    (h : 0 < (of fun i j => v i * (w j * U i j)).det) : 0 < U.det := by
  have e := det_mul_column v (of fun i j => w j * U i j)
  change (of fun i j => v i * ((of fun i j => w j * U i j) i j)).det > 0 at h
  rw [e, det_mul_row] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (prod_pos fun i _ => hv i).le)
    (prod_pos fun j _ => hw j).le

private lemma eventually_det (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < (of fun i j : Fin (r + 1) =>
      seqH p a b r (n + i + j.rev)).det := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨x, y, hx, hy, hy₁, hs, hm⟩ := roots (p : ℝ) hp₁
  have hx₀ := hp₀.trans hx
  obtain ⟨A, B, hA, h⟩ := binet p a b ha hb hx₀ hy hs hm
  obtain ⟨z, hz, ht⟩ := tilt (hy₁.trans_le hp₁) r
  have hz₀ : 0 < z := zero_lt_one.trans hz
  let U (n : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := of fun i j => entry p a b x r i j n
  let V (n : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    of fun i j => U n i j / (speed p x z i j) ^ n
  let D : Fin (r + 1) → ℝ := fun i => diagonalValue p b x A r i
  have hlim : Tendsto V atTop (𝓝 (diagonal D)) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    simpa only [V, U, D, of_apply, diagonal_apply, Fin.ext_iff] using
      entry_limit p a b hp₀ hx hz r (hy₁.trans_le hp₁) ht h i j (by omega) (by omega)
  have hdiag : 0 < (diagonal D).det := by
    rw [det_diagonal]; apply prod_pos; intro i _
    dsimp only [D, diagonalValue]; split <;> positivity
  have hd := (continuous_id.matrix_det.continuousAt.tendsto.comp hlim).eventually_const_lt hdiag
  filter_upwards [hd] with n hn
  have hU : 0 < (U n).det := by
    let v (i : Fin (r + 1)) := (z ^ i.val / (if i.val = 0 then x else (p : ℝ))) ^ n
    let w (j : Fin (r + 1)) := (1 / z ^ j.val) ^ n
    apply det_pos_of_scaled (U n) v w
    · intro i; dsimp only [v]; split <;> positivity
    · intro j; dsimp only [w]; positivity
    · have e : (of fun i j => v i * (w j * U n i j)) = V n := by
        ext i j
        change v i * (w j * U n i j) = U n i j / speed p x z i j ^ n
        dsimp only [v, w, speed]
        simp only [div_pow, mul_pow, one_pow]
        field_simp
      rwa [e]
  have e : (of fun i j : Fin (r + 1) => diff (fun _ => (p : ℝ))
      (diff (fun k => if k = 0 then x else (p : ℝ)) (seqH p a b r) i) j.rev n) = U n := by
    ext i j
    have hj : j.rev.val = r - j.val := by rw [Fin.val_rev]; omega
    rw [of_apply, hj]; rfl
  rw [← det_differences (fun k => if k = 0 then x else (p : ℝ)) (fun _ => (p : ℝ)), e]
  exact hU

end HyperFibonacciToeplitz

open HyperFibonacciToeplitz in
/-- **Eventual positivity of hyper-Fibonacci Toeplitz determinants.** Let $p, a, b$ be integers
with $p \ge 1$, $a \ge 0$ and $b > 0$, and let $W^{(r)}_{p,n}$ denote the generalized
hyper-Fibonacci numbers. For every natural number $m \ge 1$ there is a natural number $N$ such
that for every $n \ge N$ the $m \times m$ Toeplitz matrix with entry $W^{(m-1)}_{p,n+i-j}$ in row
$i$ and column $j$ ($0 \le i, j < m$) has positive determinant.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Theorem 8 (`jis-2026-26.2.5-thm-8`). -/
public theorem generalizedHyperFibonacci_toeplitz_det_eventually_pos (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (m : ℕ) (hm : 1 ≤ m) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (Matrix.of fun i j : Fin m =>
      generalizedHyperFibonacci p a b (m - 1) (n + i - j)).det := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (eventually_det p a b hp ha hb r)
  refine ⟨K + r, fun n hn => ?_⟩
  have hd := hK (n - r) (by omega)
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of fun i j =>
    generalizedHyperFibonacci p a b r (n + i - j)
  have hM : M.map (Int.castRingHom ℝ) = Matrix.of fun i j : Fin (r + 1) =>
      seqH p a b r (n - r + i + j.rev) := by
    ext i j
    have e : n + i.val - j.val = n - r + i.val + j.rev.val := by rw [Fin.val_rev]; omega
    change (generalizedHyperFibonacci p a b r (n + i.val - j.val) : ℝ) = _
    rw [e]; rfl
  rw [← hM] at hd
  have e := (Int.castRingHom ℝ).map_det M
  change (M.det : ℝ) = (M.map (Int.castRingHom ℝ)).det at e
  rw [← e] at hd
  change 0 < M.det
  exact_mod_cast hd

end MetaMathlibExt
