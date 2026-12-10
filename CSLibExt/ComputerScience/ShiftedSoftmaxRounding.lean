/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.List.FinRange

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Rounding error of the shifted softmax

`Cslib.MachineLearning.IsShiftedSoftmaxEvaluation` describes the two-pass evaluation.
`Cslib.MachineLearning.softmax_shifted_rounding_error` bounds its relative infinity-norm error.

## Main results

* `Cslib.MachineLearning.softmax_shifted_rounding_error`.

## References

P. Blanchard, D. J. Higham and N. J. Higham, "Accurately computing the
log-sum-exp and softmax functions", IMA Journal of Numerical Analysis 41(4)
(2021), MIMS EPrint 2019.16, Algorithm 4.1 and Theorem 4.3, with the basic arithmetic model
(1.7) of Section 1 and the exponential error of (2.3) and (3.1).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning

/-- The data $x$, $k$, $u$ and $\hat g$ form a shifted-softmax evaluation when $\hat g$ is the
output of the two-pass shifted softmax with shift index $k$ under relative errors at most $u$: there
exist an order of the indices other than $k$ and errors $\delta\mathrm{sub}_i, \delta\mathrm{exp}_i,
\delta\mathrm{add}_i, \delta\mathrm{div}_i, \delta\mathrm{den}$ of absolute value at most $u$
such that, with $z_i = (x_i - x_k)(1 + \delta\mathrm{sub}_i)$ and
$w_i = \exp(z_i)(1 + \delta\mathrm{exp}_i)$, starting from $s = 0$ and updating
$s = (s + w_i)(1 + \delta\mathrm{add}_i)$ along that order, $d = (1 + s)(1 + \delta\mathrm{den})$
is computed once and $\hat g_i = (w_i / d)(1 + \delta\mathrm{div}_i)$ for every $i$.
The exponential at $k$ is rounded too, while the denominator uses the literal $1$. The
predicate allows any $k$ and any order; the rounding-error bound requires $k$ to be an index of
a maximal entry.

Source: P. Blanchard, D. J. Higham and N. J. Higham, MIMS EPrint 2019.16, Algorithm 4.1,
whose line 1 selects $a = x_k = \max_i x_i$ and whose lines 3–5 loop over `i = 1:n` and add the
weight only for $i \ne k$; the predicate generalizes this to any $k$ and any order. -/
def IsShiftedSoftmaxEvaluation {n : ℕ} (x : Fin n → ℝ) (k : Fin n)
    (u : ℝ) (gHat : Fin n → ℝ) : Prop :=
  ∃ (order : List (Fin n)) (z w : Fin n → ℝ)
    (δsub δexp δadd δdiv : Fin n → ℝ) (δden d : ℝ),
    order.Perm ((List.finRange n).filter (fun i => i != k)) ∧
    (∀ i, |δsub i| ≤ u) ∧
    (∀ i, |δexp i| ≤ u) ∧
    (∀ i, |δadd i| ≤ u) ∧
    (∀ i, |δdiv i| ≤ u) ∧
    |δden| ≤ u ∧
    (∀ i, z i = (x i - x k) * (1 + δsub i)) ∧
    (∀ i, w i = Real.exp (z i) * (1 + δexp i)) ∧
    d = (1 + order.foldl (fun s i => (s + w i) * (1 + δadd i)) 0) *
      (1 + δden) ∧
    ∀ i, gHat i = (w i / d) * (1 + δdiv i)

private lemma round_error (y v δ u : ℝ) (hv : 0 ≤ v)
    (hδ : |δ| ≤ u) :
    |y * (1 + δ) - v| ≤ |y - v| * (1 + u) + v * u := by
  have h1 : |1 + δ| ≤ 1 + u := by
    calc |1 + δ| ≤ |(1 : ℝ)| + |δ| := abs_add_le _ _
      _ ≤ 1 + u := by simpa using hδ
  calc |y * (1 + δ) - v| = |(y - v) * (1 + δ) + v * δ| := by congr 1; ring
    _ ≤ |(y - v) * (1 + δ)| + |v * δ| := abs_add_le _ _
    _ = |y - v| * |1 + δ| + v * |δ| := by rw [abs_mul, abs_mul, abs_of_nonneg hv]
    _ ≤ |y - v| * (1 + u) + v * u :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hδ hv)

private lemma weight_error (t δ ε r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hru : r * u ≤ 1) (ht : |t| ≤ r)
    (hδ : |δ| ≤ u) (hε : |ε| ≤ u) :
    |Real.exp (t * (1 + δ)) * (1 + ε) - Real.exp t| ≤
      Real.exp t * ((r + 1) * u + (2 * r ^ 2 + r) * u ^ 2) := by
  have htd : |t * δ| ≤ r * u := by
    rw [abs_mul]
    exact mul_le_mul ht hδ (abs_nonneg _) hr
  have hs : |Real.exp (t * δ) - 1| ≤ r * u + r ^ 2 * u ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (htd.trans hru)
    have hsq : (t * δ) ^ 2 ≤ (r * u) ^ 2 := by
      nlinarith [sq_abs (t * δ), abs_nonneg (t * δ)]
    calc |Real.exp (t * δ) - 1| ≤
        |Real.exp (t * δ) - 1 - t * δ| + |t * δ| := by
          simpa using abs_sub_le (Real.exp (t * δ) - 1) (t * δ) 0
      _ ≤ r * u + r ^ 2 * u ^ 2 := by nlinarith
  have he : |Real.exp (t * (1 + δ)) - Real.exp t| ≤
      Real.exp t * (r * u + r ^ 2 * u ^ 2) := by
    rw [show t * (1 + δ) = t + t * δ by ring, Real.exp_add,
      show Real.exp t * Real.exp (t * δ) - Real.exp t =
        Real.exp t * (Real.exp (t * δ) - 1) by ring,
      abs_mul, abs_of_pos (Real.exp_pos t)]
    exact mul_le_mul_of_nonneg_left hs (Real.exp_pos t).le
  have hround := round_error (Real.exp (t * (1 + δ))) (Real.exp t) ε u
    (Real.exp_pos t).le hε
  have hc : (r * u + r ^ 2 * u ^ 2) * (1 + u) + u ≤
      (r + 1) * u + (2 * r ^ 2 + r) * u ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg r) (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1))]
  calc _ ≤ Real.exp t * (r * u + r ^ 2 * u ^ 2) * (1 + u) + Real.exp t * u :=
      hround.trans (add_le_add (mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ 1 + u)) le_rfl)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos t).le]

private def accumulationRemainder (a b : ℝ) : ℕ → ℝ
  | 0 => b
  | m + 1 => 2 * (accumulationRemainder a b m + b) + a + m

private lemma accumulationRemainder_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : ℕ) : 0 ≤ accumulationRemainder a b m := by
  induction m with
  | zero => exact hb
  | succ m ih => simp only [accumulationRemainder]; positivity

private lemma accumulation_error {ι : Type*} (order : List ι) (v w δ : ι → ℝ)
    (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hδ : ∀ i, |δ i| ≤ u)
    (hw : ∀ i, |w i - v i| ≤ v i * (a * u + b * u ^ 2)) :
    |order.foldl (fun s i => (s + w i) * (1 + δ i)) 0 - (order.map v).sum| ≤
      (order.map v).sum * ((a + order.length) * u +
        accumulationRemainder a b order.length * u ^ 2) := by
  induction order using List.reverseRecOn with
  | nil => simp
  | append_singleton order i ih =>
    let T := (order.map v).sum
    let s := order.foldl (fun s i => (s + w i) * (1 + δ i)) 0
    let m := order.length
    let K := accumulationRemainder a b m
    have hT : 0 ≤ T := List.sum_nonneg (by simpa using fun i (_ : i ∈ order) => hv i)
    have hK : 0 ≤ K := accumulationRemainder_nonneg a b ha hb m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hs : |s + w i - (T + v i)| ≤
        (T + v i) * ((a + m) * u + (K + b) * u ^ 2) := by
      calc _ = |(s - T) + (w i - v i)| := by congr 1; ring
        _ ≤ |s - T| + |w i - v i| := abs_add_le _ _
        _ ≤ T * ((a + m) * u + K * u ^ 2) + v i * (a * u + b * u ^ 2) :=
          add_le_add ih (hw i)
        _ ≤ _ := by nlinarith [mul_nonneg hT (mul_nonneg hb (sq_nonneg u)),
          mul_nonneg (hv i) (mul_nonneg hK (sq_nonneg u)),
          mul_nonneg (hv i) (mul_nonneg hm hu)]
    have hTv := add_nonneg hT (hv i)
    have hround := round_error (s + w i) (T + v i) (δ i) u hTv (hδ i)
    have hp : ((a + m) * u + (K + b) * u ^ 2) * (1 + u) + u ≤
        (a + (m + 1)) * u + (2 * (K + b) + a + m) * u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ K + b)
        (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1))]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, List.length_append, List.length_cons, List.length_nil,
      Nat.cast_add, Nat.cast_one, zero_add, accumulationRemainder]
    change |(s + w i) * (1 + δ i) - (T + v i)| ≤
      (T + v i) * ((a + (m + 1)) * u + (2 * (K + b) + a + m) * u ^ 2)
    calc _ ≤ (T + v i) * (((a + m) * u + (K + b) * u ^ 2) * (1 + u) + u) := by
          nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ 1 + u)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hTv

private noncomputable def denominatorLinear (n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) - 1) / n * (r + n) + 1

private def denominatorQuadratic (n : ℕ) (r : ℝ) : ℝ :=
  2 * accumulationRemainder (r + 1) (2 * r ^ 2 + r) (n - 1) + r + n


private lemma evaluation_error (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ)
    (k : Fin n) (hmax : ∀ i, x i ≤ x k) (r : ℝ) (hr : 0 ≤ r)
    (hspread : ∀ i, |x i - x k| ≤ r) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hru : r * u ≤ 1) (gHat : Fin n → ℝ)
    (heval : IsShiftedSoftmaxEvaluation x k u gHat)
    (he : denominatorLinear n r * u + denominatorQuadratic n r * u ^ 2 ≤ 1 / 2) :
    ‖softmax x - gHat‖ / ‖softmax x‖ ≤
      (((r + 2) * u + (2 * (2 * r ^ 2 + r) + (r + 1)) * u ^ 2) +
        (denominatorLinear n r * u + denominatorQuadratic n r * u ^ 2)) /
        (1 - (denominatorLinear n r * u + denominatorQuadratic n r * u ^ 2)) := by
  classical
  obtain ⟨order, z, w, δsub, δexp, δadd, δdiv, δden, d,
    hp, hsub, hexp, hadd, hdiv, hden, hz, hw, hd, hg⟩ := heval
  let v := fun i => Real.exp (x i - x k)
  let S := ∑ i, v i
  let T := (order.map v).sum
  let s := order.foldl (fun s i => (s + w i) * (1 + δadd i)) 0
  let a := r + 1
  let b := 2 * r ^ 2 + r
  let K := accumulationRemainder a b (n - 1)
  let D := denominatorLinear n r
  let Q := denominatorQuadratic n r
  let e := D * u + Q * u ^ 2
  let f := (r + 2) * u + (2 * b + a) * u ^ 2
  have hv : ∀ i, 0 < v i := fun i => Real.exp_pos _
  have hv1 : ∀ i, v i ≤ 1 := fun i => Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hmax i))
  have hvk : v k = 1 := by simp [v]
  have hnodup : order.Nodup := hp.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hset : order.toFinset = Finset.univ.erase k := by
    ext i
    simp only [List.mem_toFinset, hp.mem_iff, List.mem_filter, List.mem_finRange,
      true_and, bne_iff_ne, Finset.mem_erase, Finset.mem_univ, and_true]
  have hlen : order.length = n - 1 := by
    rw [← List.toFinset_card_of_nodup hnodup, hset,
      Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp
  have hTS : T + 1 = S := by
    rw [← hvk]
    change (order.map v).sum + v k = ∑ i, v i
    rw [← List.sum_toFinset v hnodup, hset]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
  have hT : 0 ≤ T := List.sum_nonneg (by simpa using fun i (_ : i ∈ order) => (hv i).le)
  have hS : 0 < S := by linarith only [hTS, hT]
  have hSn : S ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ v (1 : ℝ) (fun i _ => hv1 i)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ a := by dsimp [a]; linarith only [hr]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hK : 0 ≤ K := accumulationRemainder_nonneg a b ha hb _
  have hD : 0 ≤ D := by dsimp [D, denominatorLinear]; positivity
  have hQ : 0 ≤ Q := by change 0 ≤ 2 * K + r + n; positivity
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hf0 : 0 ≤ f := by dsimp [f]; positivity
  have he1 : e ≤ 1 / 2 := he
  have hepos : 0 < 1 - e := by linarith only [he1]
  have hweight : ∀ i, |w i - v i| ≤ v i * (a * u + b * u ^ 2) := by
    intro i
    rw [hw i, hz i]
    exact weight_error _ _ _ r u hr hu hu1 hru (hspread i) (hsub i) (hexp i)
  have hs : |s - T| ≤ T * ((r + n) * u + K * u ^ 2) := by
    have h := accumulation_error order v w δadd a b u ha hb hu hu1
      (fun i => (hv i).le) hadd hweight
    rw [hlen, Nat.cast_sub hn, Nat.cast_one] at h
    simpa [a] using h
  have hcoef : T * (r + n) ≤ S * (D - 1) := by
    have hfrac : T * n ≤ S * ((n : ℝ) - 1) := by nlinarith only [hTS, hSn]
    have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
    have hEq : (D - 1) * n = ((n : ℝ) - 1) * (r + n) := by
      dsimp [D, denominatorLinear]
      field_simp
      ring
    nlinarith only [hnR, hEq, mul_le_mul_of_nonneg_left hEq.le hS.le,
      mul_le_mul_of_nonneg_left hEq.ge hS.le,
      mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ r + (n : ℝ))]
  have hds : |d - S| ≤ S * e := by
    have h := round_error (1 + s) S δden u hS.le hden
    rw [← hd] at h
    have heq : |1 + s - S| = |s - T| := by congr 1; linarith only [hTS]
    rw [heq] at h
    have hsmall : ((r + (n : ℝ)) * u + K * u ^ 2) * (1 + u) ≤
        (r + n) * u + (2 * K + r + n) * u ^ 2 := by
      nlinarith only [mul_nonneg hK (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1))]
    have hbound : |d - S| ≤ T * ((r + n) * u + Q * u ^ 2) + S * u := by
      calc _ ≤ T * ((r + n) * u + K * u ^ 2) * (1 + u) + S * u :=
          h.trans (add_le_add (mul_le_mul_of_nonneg_right hs (by linarith only [hu] : 0 ≤ 1 + u)) le_rfl)
        _ ≤ _ := by change _ ≤ T * ((r + n) * u + (2 * K + r + n) * u ^ 2) + S * u
                    nlinarith only [mul_le_mul_of_nonneg_left hsmall hT]
    dsimp [e]
    nlinarith only [hbound, mul_le_mul_of_nonneg_right hcoef hu,
      mul_nonneg (by linarith only [hTS] : 0 ≤ S - T) (mul_nonneg hQ (sq_nonneg u))]
  have hdLower : S * (1 - e) ≤ d := by
    have h := neg_abs_le (d - S)
    nlinarith only [hds, h]
  have hdpos : 0 < d := (mul_pos hS hepos).trans_le hdLower
  have hnum : ∀ i, |w i * (1 + δdiv i) - v i| ≤ v i * f := by
    intro i
    have h := round_error (w i) (v i) (δdiv i) u (hv i).le (hdiv i)
    have hc : (a * u + b * u ^ 2) * (1 + u) + u ≤ f := by
      dsimp [f, a]
      nlinarith only [mul_nonneg hb (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1))]
    calc _ ≤ v i * (a * u + b * u ^ 2) * (1 + u) + v i * u :=
        h.trans (add_le_add (mul_le_mul_of_nonneg_right (hweight i) (by linarith only [hu] : 0 ≤ 1 + u)) le_rfl)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hc (hv i).le]
  have hgExact : ∀ i, softmax x i = v i / S := by
    intro i
    simpa [softmax, Real.softmax, v, S, sub_eq_add_neg] using
      (Real.softmax_add_const x (-x k) i).symm
  have hcoordinate : ∀ i, |softmax x i - gHat i| ≤ (1 / S) * ((f + e) / (1 - e)) := by
    intro i
    rw [hgExact i, hg i, div_mul_eq_mul_div]
    have hnumerator : |v i * d - S * (w i * (1 + δdiv i))| ≤ S * (e + f) := by
      calc _ = |v i * (d - S) - S * (w i * (1 + δdiv i) - v i)| := by congr 1; ring
        _ ≤ |v i * (d - S)| + |S * (w i * (1 + δdiv i) - v i)| := abs_sub _ _
        _ = v i * |d - S| + S * |w i * (1 + δdiv i) - v i| := by
          rw [abs_mul, abs_mul, abs_of_pos (hv i), abs_of_pos hS]
        _ ≤ v i * (S * e) + S * (v i * f) :=
          add_le_add (mul_le_mul_of_nonneg_left hds (hv i).le)
            (mul_le_mul_of_nonneg_left (hnum i) hS.le)
        _ ≤ S * (e + f) := by
          nlinarith only [mul_nonneg hS.le (mul_nonneg (sub_nonneg.mpr (hv1 i)) (add_nonneg he0 hf0))]
    calc |v i / S - w i * (1 + δdiv i) / d| =
        |v i * d - S * (w i * (1 + δdiv i))| / (S * d) := by
          rw [← abs_of_pos (mul_pos hS hdpos), ← abs_div]
          congr 1
          field_simp
      _ ≤ (S * (e + f)) / (S * d) := div_le_div_of_nonneg_right hnumerator (mul_pos hS hdpos).le
      _ = (e + f) / d := by rw [mul_div_mul_left _ _ hS.ne']
      _ ≤ (e + f) / (S * (1 - e)) :=
        div_le_div_of_nonneg_left (add_nonneg he0 hf0) (mul_pos hS hepos) hdLower
      _ = (1 / S) * ((f + e) / (1 - e)) := by field_simp; ring
  have hNorm : 1 / S ≤ ‖softmax x‖ := by
    have h := norm_le_pi_norm (softmax x) k
    rw [hgExact k, hvk, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hS)] at h
    exact h
  have hNormPos : 0 < ‖softmax x‖ := (one_div_pos.mpr hS).trans_le hNorm
  apply (div_le_iff₀ hNormPos).mpr
  change ‖softmax x - gHat‖ ≤ ((f + e) / (1 - e)) * ‖softmax x‖
  have hF : 0 ≤ (f + e) / (1 - e) := div_nonneg (add_nonneg hf0 he0) hepos.le
  calc _ ≤ (1 / S) * ((f + e) / (1 - e)) :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg (one_div_pos.mpr hS).le hF)).mpr
        (fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hcoordinate i)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hNorm hF]

private lemma quotient_error (A B E e u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (heE : e ≤ E * u)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (A * u + B * u ^ 2) / (1 - e) ≤
      A * u + (B + 2 * E * (A + B)) * u ^ 2 := by
  have hpos : 0 < 1 - e := by linarith only [he1]
  have hN : 0 ≤ A * u + B * u ^ 2 := by positivity
  have hrecip : 1 ≤ (1 + 2 * e) * (1 - e) := by nlinarith only [he0, he1]
  have hbound : A * u + B * u ^ 2 ≤ (A + B) * u := by
    nlinarith only [mul_nonneg hB (mul_nonneg hu (sub_nonneg.mpr hu1))]
  calc
    _ ≤ (A * u + B * u ^ 2) * (1 + 2 * e) := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hrecip hN]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right heE hN
      have h2 := mul_le_mul_of_nonneg_right hbound (mul_nonneg hE hu)
      nlinarith only [h1, h2]

/-- For fixed nonempty finite real scores, the two-pass shifted softmax has
relative infinity-norm error at most
`(n + 2 + 2 * (x_max - x_min)) * u + C * u^2` for sufficiently small positive
unit roundoff. The constants are uniform over the maximizing and minimizing
indices, accumulation orders, and all admissible per-operation rounding errors.
The norm on `Fin n → ℝ` is the infinity norm. For `u < 1`, an exponential that underflows
to zero violates the model; a subnormal result may still satisfy it. This task differs from
`Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax.exists_relative_error_le`, whose evaluation
fixes the index order and rounds `1 + s` separately for each coordinate.

Source: P. Blanchard, D. J. Higham and N. J. Higham, "Accurately computing the
log-sum-exp and softmax functions", IMA Journal of Numerical Analysis 41(4)
(2021), MIMS EPrint 2019.16, Algorithm 4.1 and Theorem 4.3, with the basic arithmetic model
(1.7) of Section 1 and the exponential error of (2.3) and (3.1). -/
public theorem softmax_shifted_rounding_error (n : ℕ) (hn : 1 ≤ n)
    (x : Fin n → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ (k l : Fin n) (hmax : ∀ i, x i ≤ x k) (hmin : ∀ i, x l ≤ x i)
        (u : ℝ) (hu : 0 < u) (hu₀ : u ≤ u₀)
        (gHat : Fin n → ℝ) (heval : IsShiftedSoftmaxEvaluation x k u gHat),
        ‖softmax x - gHat‖ / ‖softmax x‖ ≤
          ((n : ℝ) + 2 + 2 * (x k - x l)) * u + C * u ^ 2
    := by
  classical
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ x hnonempty
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_min_image Finset.univ x hnonempty
  have hmax₀ : ∀ i, x i ≤ x k₀ := fun i => hk₀ i (Finset.mem_univ i)
  have hmin₀ : ∀ i, x l₀ ≤ x i := fun i => hl₀ i (Finset.mem_univ i)
  let r := x k₀ - x l₀
  let D := denominatorLinear n r
  let Q := denominatorQuadratic n r
  let A := r + 2 + D
  let B := 2 * (2 * r ^ 2 + r) + (r + 1) + Q
  let E := D + Q + r + 1
  let C := B + 2 * E * (A + B)
  have hr : 0 ≤ r := sub_nonneg.mpr (hmin₀ k₀)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 ≤ D := by dsimp [D, denominatorLinear]; positivity
  have hQ : 0 ≤ Q := by
    have hK := accumulationRemainder_nonneg (r + 1) (2 * r ^ 2 + r)
      (by linarith only [hr]) (by positivity) (n - 1)
    change 0 ≤ 2 * accumulationRemainder (r + 1) (2 * r ^ 2 + r) (n - 1) + r + n
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hEp : 0 < 2 * (E + 1) := by linarith only [hE]
  have hAL : A ≤ (n : ℝ) + 2 + 2 * r := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
    have hEq : D * n = ((n : ℝ) - 1) * (r + n) + n := by
      dsimp [D, denominatorLinear]
      field_simp
    dsimp [A]
    nlinarith only [hEq, hnR, hr]
  refine ⟨C, hC, min 1 (1 / (2 * (E + 1))), lt_min zero_lt_one (one_div_pos.mpr hEp), ?_⟩
  intro k l hmax hmin u hu hu₀ gHat heval
  have hk : x k = x k₀ := le_antisymm (hmax₀ k) (hmax k₀)
  have hl : x l = x l₀ := le_antisymm (hmin l₀) (hmin₀ l)
  have hspread : ∀ i, |x i - x k| ≤ r := by
    intro i
    rw [abs_of_nonpos (sub_nonpos.mpr (hmax i)), hk]
    dsimp [r]
    linarith only [hmin₀ i]
  have hu1 : u ≤ 1 := hu₀.trans (min_le_left _ _)
  have huE : (E + 1) * u ≤ 1 / 2 := by
    have h := (le_div_iff₀ hEp).mp (hu₀.trans (min_le_right _ _))
    nlinarith only [h]
  have hru : r * u ≤ 1 := by
    have hEr : r ≤ E + 1 := by dsimp [E]; linarith only [hD, hQ]
    nlinarith only [huE, mul_le_mul_of_nonneg_right hEr hu.le]
  let e := D * u + Q * u ^ 2
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have heE : e ≤ E * u := by
    have hDE : D + Q ≤ E := by dsimp [E]; linarith only [hr]
    dsimp [e]
    nlinarith only [mul_nonneg hQ (mul_nonneg hu.le (sub_nonneg.mpr hu1)),
      mul_le_mul_of_nonneg_right hDE hu.le]
  have he1 : e ≤ 1 / 2 := by nlinarith only [heE, huE, hu.le]
  calc
    ‖softmax x - gHat‖ / ‖softmax x‖ ≤ (A * u + B * u ^ 2) / (1 - e) := by
      convert evaluation_error n hn x k hmax r hr hspread u hu.le hu1 hru gHat heval he1 using 1
      congr 1
      dsimp only [A, B, e]
      ring
    _ ≤ A * u + C * u ^ 2 := quotient_error A B E e u hA hB hE he0 he1 heE hu.le hu1
    _ ≤ ((n : ℝ) + 2 + 2 * (x k - x l)) * u + C * u ^ 2 := by
      rw [hk, hl]
      nlinarith only [mul_le_mul_of_nonneg_right hAL hu.le]

end Cslib.MachineLearning
