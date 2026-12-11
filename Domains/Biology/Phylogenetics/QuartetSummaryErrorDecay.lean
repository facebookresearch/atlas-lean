/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error probability of the four-taxon quartet summary method

Count the correct topology and its two rivals in independent draws, then select uniformly
among the most frequent topologies. Two applications of the binomial theorem give an exponential
upper bound. Keeping the middle binomial term when comparing the first two topologies loses
only a polynomial factor and gives the matching lower rate. At two draws, one of the factorials
in the published finite-sample Stirling bound can have argument zero.
-/

@[expose] public section

namespace QuartetSummary

open Finset Filter Real
open scoped Topology Asymptotics

/-- For nonnegative integer counts `i, j, h` of the correct topology and its two rivals,
choose uniformly among all maximizers. The conditional error is zero for a strict win, one
for a loss, one half for a two-way tie at the top, and two thirds for a three-way tie.
Sources: Chan, Li and Scornavacca, J. Math. Biol. 85 (2022), 22, §2,
https://doi.org/10.1007/s00285-022-01786-4. -/
noncomputable def tieError (i j h : ℕ) : ℝ :=
  if max j h < i then 0 else if i < max j h then 1 else if j = h then 2 / 3 else 1 / 2

/-- For `n` independent four-taxon gene trees, the correct topology has probability `p ∈ [0,1]`
and each other topology has probability `q = (1-p)/2`. Sum the uniform-tie error over the
multinomial count triples `(i,k-i,n-k)`, choosing the `k` positions of the first two topologies
and then the `i` correct positions. The formula is a polynomial outside its probability domain.
Sources: Chan, Li and Scornavacca, J. Math. Biol. 85 (2022), 22, §2, proof of Theorem 1,
https://doi.org/10.1007/s00285-022-01786-4. -/
noncomputable def errorProbability (n : ℕ) (p : ℝ) : ℝ :=
  let q := (1 - p) / 2
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
    ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
      (p ^ i * q ^ (k - i) * q ^ (n - k) * tieError i (k - i) (n - k))

/-- For correct-topology probability `1/3 < p < 1`, the optimizing tied frequency is
`c = 1/(2 + √((1-p)/(2p)))`. The expression is totalized for other real inputs.
Sources: Chan, Li and Scornavacca, J. Math. Biol. 85 (2022), 22, Equation (1),
https://doi.org/10.1007/s00285-022-01786-4. -/
noncomputable def tieFrequency (p : ℝ) : ℝ := 1 / (2 + √((1 - p) / (2 * p)))

/-- For `1/3 < p < 1`, the multinomial asymptotic log-mass per draw on the boundary `(x,x,1-2x)`
with `0 < x < 1/2` is `-2x log x - (1-2x) log(1-2x) + x log p + (1-x) log((1-p)/2)`.
The formula uses the total real logarithm, including `log 0 = 0` at an endpoint.
Sources: Chan, Li and Scornavacca, J. Math. Biol. 85 (2022), 22, Definition 1 and Theorem 3,
https://doi.org/10.1007/s00285-022-01786-4. -/
noncomputable def boundaryRate (p x : ℝ) : ℝ :=
  -2 * x * log x - (1 - 2 * x) * log (1 - 2 * x) + x * log p + (1 - x) * log ((1 - p) / 2)

private noncomputable def countSum (n : ℕ) (g : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
    ∑ i ∈ range (k + 1), (k.choose i : ℝ) * g i (k - i) (n - k)

private lemma countSum_mono {n : ℕ} {f g : ℕ → ℕ → ℕ → ℝ}
    (hle : ∀ i j h, f i j h ≤ g i j h) : countSum n f ≤ countSum n g := by
  unfold countSum
  gcongr with k hk i hi
  exact hle ..

private lemma countSum_add (n : ℕ) (f g : ℕ → ℕ → ℕ → ℝ) :
    countSum n (fun i j h ↦ f i j h + g i j h) = countSum n f + countSum n g := by
  simp only [countSum, mul_add, sum_add_distrib]

private lemma countSum_pow (n : ℕ) (a b d : ℝ) :
    countSum n (fun i j h ↦ a ^ i * b ^ j * d ^ h) = (a + b + d) ^ n := by
  rw [countSum, add_pow (a + b) d]
  apply sum_congr rfl
  intro k hk
  rw [add_pow a b, sum_mul]
  rw [mul_comm (n.choose k : ℝ)]
  congr 1
  apply sum_congr rfl
  intros
  ring

private lemma loss_nonneg (i j h : ℕ) : 0 ≤ tieError i j h := by
  unfold tieError
  split_ifs <;> norm_num

private lemma loss_le_one (i j h : ℕ) : tieError i j h ≤ 1 := by
  unfold tieError
  split_ifs <;> norm_num

private lemma half_le_loss {i j : ℕ} (hij : i ≤ j) (h : ℕ) : 1 / 2 ≤ tieError i j h := by
  have hle := hij.trans (le_max_left j h)
  simp only [tieError, ite_eq_right (not_lt.mpr hle)]
  split_ifs <;> norm_num

private lemma tilt_pair {p q s : ℝ} (hq : 0 ≤ q) (hqs : q ≤ s) (hsq : p * q = s * s)
    {i j : ℕ} (hij : i ≤ j) : p ^ i * q ^ j ≤ s ^ i * s ^ j := by
  have hs : 0 ≤ s := hq.trans hqs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [pow_add, ← mul_assoc, ← mul_pow, hsq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqs _) (by positivity)

private lemma count_upper {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hqs : q ≤ s)
    (hsq : p * q = s * s) (i j h : ℕ) :
    p ^ i * q ^ j * q ^ h * tieError i j h ≤ s ^ i * s ^ j * q ^ h + s ^ i * q ^ j * s ^ h := by
  have hs := hq.trans hqs
  by_cases hw : max j h < i
  · simp only [tieError, ite_eq_left hw, mul_zero]
    positivity
  calc
    _ ≤ p ^ i * q ^ j * q ^ h := mul_le_of_le_one_right (by positivity) (loss_le_one ..)
    _ ≤ _ := by
      rcases le_max_iff.mp (le_of_not_gt hw) with hj | hh
      · have ht := mul_le_mul_of_nonneg_right (tilt_pair hq hqs hsq hj) (pow_nonneg hq h)
        linarith [show 0 ≤ s ^ i * q ^ j * s ^ h by positivity]
      · have ht := mul_le_mul_of_nonneg_right (tilt_pair hq hqs hsq hh) (pow_nonneg hq j)
        linarith [show 0 ≤ s ^ i * s ^ j * q ^ h by positivity]

private lemma central_choose {k n : ℕ} (hkn : k ≤ n) :
    (2 : ℝ) ^ k ≤ ((n : ℝ) + 1) * k.choose (k / 2) := by
  have h : 2 ^ k ≤ (k + 1) * k.choose (k / 2) := calc
    _ = ∑ i ∈ range (k + 1), k.choose i := (Nat.sum_range_choose k).symm
    _ ≤ ∑ _i ∈ range (k + 1), k.choose (k / 2) :=
      sum_le_sum fun i _ ↦ Nat.choose_le_middle i k
    _ = _ := by simp
  exact_mod_cast h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hkn))

private lemma central_weight {p q s : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hsq : p * q = s * s) (k : ℕ) :
    q * s ^ k ≤ p ^ (k / 2) * q ^ (k - k / 2) := by
  let i := k / 2
  change q * s ^ k ≤ p ^ i * q ^ (k - i)
  have h : k = i + i ∨ k = i + i + 1 := by dsimp [i]; omega
  rcases h with h | h
  · rw [show k - i = i by omega, ← mul_pow, hsq, mul_pow, h, pow_add]
    exact mul_le_of_le_one_left (by positivity) hq1
  · rw [show k - i = i + 1 by omega, pow_succ, ← mul_assoc, ← mul_pow, hsq,
      mul_pow, h, pow_succ, pow_add]
    calc
      _ = (s ^ i * s ^ i * q) * s := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1

private lemma row_lower {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsq : p * q = s * s) {n k : ℕ} (hk : k ≤ n) (h : ℕ) :
    q * (2 * s) ^ k * q ^ h ≤ (2 * ((n : ℝ) + 1)) *
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (p ^ i * q ^ (k-i) * q ^ h * tieError i (k-i) h) := by
  let i := k / 2
  have ha := central_choose hk
  have hb := central_weight hq hq1 hs hs1 hsq k
  have hc : (1 : ℝ) ≤ 2 * tieError i (k-i) h := by
    have hij : i ≤ k - i := by dsimp [i]; omega
    linarith [half_le_loss hij h]
  have hterm := mul_le_mul ha hb (by positivity : 0 ≤ q * s ^ k)
    (by positivity : 0 ≤ ((n : ℝ) + 1) * k.choose (k / 2))
  have ht := mul_le_mul_of_nonneg_right hterm (pow_nonneg hq h)
  have hfac : 0 ≤ ((n : ℝ) + 1) * k.choose i * (p ^ i * q ^ (k - i)) * q ^ h := by positivity
  have hmul := mul_le_mul_of_nonneg_left hc hfac
  have hmem : i ∈ range (k + 1) := by simp only [mem_range]; dsimp [i]; omega
  have hsingle := single_le_sum (f := fun a ↦ (k.choose a : ℝ) *
    (p ^ a * q ^ (k-a) * q ^ h * tieError a (k-a) h))
    (fun a _ ↦ by have := loss_nonneg a (k-a) h; positivity) hmem
  calc
    q * (2 * s) ^ k * q ^ h ≤ (2 * ((n : ℝ) + 1)) * ((k.choose i : ℝ) *
        (p ^ i * q ^ (k-i) * q ^ h * tieError i (k-i) h)) := by
      rw [mul_pow]
      dsimp only [i] at hmul ⊢
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)

/-- For `1/3 < p < 1` and any natural sample size `n`, write `q=(1-p)/2` and `z=2√(pq)+q`.
For independent draws with probabilities `(p,q,q)` and uniform tie-breaking, the exact error
probability lies between `q z^n/(2(n+1))` and `2 z^n`. These bounds are derived here; they are
not the Stirling bounds of Theorem 3.
Sources: Chan, Li and Scornavacca, J. Math. Biol. 85 (2022), 22, §2, proof of Theorem 1,
https://doi.org/10.1007/s00285-022-01786-4. -/
theorem errorProbability_bounds {p : ℝ} (hp : 1 / 3 < p) (hp1 : p < 1) (n : ℕ) :
    let q := (1 - p) / 2
    let z := 2 * √(p * q) + q
    q * z ^ n / (2 * ((n : ℝ) + 1)) ≤ errorProbability n p ∧ errorProbability n p ≤ 2 * z ^ n := by
  let q := (1 - p) / 2
  let s := √(p * q)
  have hp0 : 0 < p := by linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hs : 0 ≤ s := sqrt_nonneg _
  have hsq : p * q = s * s := (mul_self_sqrt (by positivity)).symm
  have hqs : q ≤ s := by nlinarith [mul_pos hq (sub_pos.mpr hqp)]
  have hs1 : s ≤ 1 := by nlinarith [mul_lt_mul_of_pos_right hp1 hq]
  change q * (2 * s + q) ^ n / _ ≤ _ ∧ _ ≤ _
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    rw [add_pow (2 * s) q, mul_sum, mul_comm (errorProbability n p)]
    unfold errorProbability
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hh := row_lower hp0.le hq.le (hqp.trans hp1).le hs hs1 hsq hk' (n-k)
    calc
      _ = (n.choose k : ℝ) * (q * (2 * s) ^ k * q ^ (n-k)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by dsimp [q]; ring)
  · change countSum n (fun i j h ↦ p ^ i * q ^ j * q ^ h * tieError i j h) ≤ 2 * (2 * s + q) ^ n
    calc
      _ ≤ _ := countSum_mono (n := n) (count_upper hp0.le hq.le hqs hsq)
      _ = _ := by
        rw [countSum_add, countSum_pow, countSum_pow, show s + q + s = s + s + q by ring]
        ring

/-- For `1/3 < p < 1` and `q=(1-p)/2`, the asymptotic log-mass per draw at
`c=1/(2+√(q/p))` equals `log(2√(pq)+q)` and is strictly negative.
Sources: the closed form `log(2√(pq)+q)` is derived here from Definition 1 of Chan, Li and
Scornavacca, J. Math. Biol. 85 (2022), 22; see also Theorem 1,
https://doi.org/10.1007/s00285-022-01786-4. -/
theorem boundaryRate_at_tieFrequency {p : ℝ} (hp : 1 / 3 < p) (hp1 : p < 1) :
    let q := (1 - p) / 2
    boundaryRate p (tieFrequency p) = log (2 * √(p * q) + q) ∧
      boundaryRate p (tieFrequency p) < 0 := by
  let q := (1 - p) / 2
  let s := √(p * q)
  let z := 2 * s + q
  have hp0 : 0 < p := by linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hs : 0 < s := sqrt_pos.2 (mul_pos hp0 hq)
  have hsq : s ^ 2 = p * q := sq_sqrt (by positivity)
  have hz : 0 < z := by dsimp [z]; positivity
  have hroot : √((1-p)/(2*p)) = q / s := by
    apply (sqrt_eq_iff_eq_sq (by positivity : 0 ≤ (1-p)/(2*p)) (by positivity)).2
    rw [div_pow, hsq]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    dsimp [q]
    ring
  have hc : tieFrequency p = s / z := by
    rw [tieFrequency, hroot]
    dsimp [z]
    field_simp
  have hv : 1 - 2 * (s / z) = q / z := by
    apply (eq_div_iff hz.ne').2
    field_simp
    dsimp [z]
    ring
  have hlogs : 2 * log s = log p + log q := by
    rw [show 2 * log s = log (s ^ 2) by rw [log_pow]; norm_num, hsq, log_mul hp0.ne' hq.ne']
  have heq : boundaryRate p (tieFrequency p) = log z := by
    rw [boundaryRate, hc, hv, log_div hs.ne' hz.ne', log_div hq.ne' hz.ne']
    change -2 * (s / z) * (log s - log z) - q / z * (log q - log z) + s / z * log p +
      (1 - s / z) * log q = log z
    field_simp
    dsimp [z]
    linear_combination -s * hlogs
  refine ⟨heq, heq.trans_lt (log_neg hz ?_)⟩
  have hlt : 2*s < p+q := by nlinarith [sq_pos_of_pos (sub_pos.mpr hqp), sq_nonneg (p+q+2*s)]
  dsimp [z]
  have hnorm : p + 2*q = 1 := by dsimp [q]; ring
  linarith

private lemma scaled_log_limit {p : ℝ} (hp : 1 / 3 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦ log (errorProbability n p) / n) atTop
      (𝓝 (boundaryRate p (tieFrequency p))) := by
  let q := (1 - p)/2
  let z := 2 * √(p*q) + q
  have hq : 0 < q := by dsimp [q]; linarith
  have hz : 0 < z := by dsimp [z]; positivity
  rw [(boundaryRate_at_tieFrequency hp hp1).1]
  change Tendsto _ _ (𝓝 (log z))
  have hc (a : ℝ) : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hn1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ log z + log q / n - log 2 / n - log ((n : ℝ) + 1) / n)
    (h := fun n : ℕ ↦ log z + log 2 / n)
  · simpa using (((tendsto_const_nhds (x := log z)).add (hc (log q))).sub (hc (log 2))).sub hl
  · simpa using (tendsto_const_nhds (x := log z)).add (hc (log 2))
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨hlo, hhi⟩ := errorProbability_bounds hp hp1 n
    change q * z ^ n / (2 * ((n : ℝ) + 1)) ≤ _ at hlo
    change _ ≤ 2 * z ^ n at hhi
    have hpos : 0 < q * z ^ n / (2 * ((n : ℝ) + 1)) := by positivity
    have he := hpos.trans_le hlo
  · have H := log_le_log hpos hlo
    rw [log_div (by positivity) (by positivity), log_mul hq.ne' (by positivity),
      log_pow, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at H
    field_simp [hn'.ne']
    linarith
  · have H := log_le_log he hhi
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), log_pow] at H
    field_simp [hn'.ne']
    linarith

/-- For `1/3 < p < 1`, independent draws on one four-taxon tree have probabilities
`p,(1-p)/2,(1-p)/2`. Selecting the most frequent topology with uniform tie-breaking gives
`log P(error) ∼ n f(p)` as `n → ∞`, where `f(p)` is the boundary log-weight at Equation (1).
Sources: Chan, Li and Scornavacca, J. Math. Biol. 85 (2022), 22, Theorem 1,
https://doi.org/10.1007/s00285-022-01786-4. -/
theorem log_errorProbability_isEquivalent {p : ℝ} (hp : 1 / 3 < p) (hp1 : p < 1) :
    (fun n : ℕ ↦ log (errorProbability n p)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * boundaryRate p (tieFrequency p)) := by
  have hf := (boundaryRate_at_tieFrequency hp hp1).2.ne
  apply Asymptotics.isEquivalent_of_tendsto_one
  have H := (scaled_log_limit hp hp1).div_const (boundaryRate p (tieFrequency p))
  change Tendsto (fun n : ℕ ↦ log (errorProbability n p) / (n * boundaryRate p (tieFrequency p)))
    atTop (𝓝 1)
  simpa [div_div, div_self hf] using H

/-- For `1/3 < p < 1` and positive sample size `n`, put `c' = round(n c)/n`, where `c` is the
optimizing tied frequency. This is the printed lower expression `n φ(c') - log n -
log(4πc'√(1-2c')) - (2-3c')/(12c'(1-2c')n) + 1/(12n+1)` with Lean's total real operations;
in particular `log 0 = 0` and `a/0 = 0`. No bound is asserted by this definition.
Sources: Chan, Li and Scornavacca, J. Math. Biol. 85 (2022), 22, Theorem 3,
https://doi.org/10.1007/s00285-022-01786-4. -/
noncomputable def stirlingLower (n : ℕ) (p : ℝ) : ℝ :=
  let x := (round ((n : ℝ) * tieFrequency p) : ℝ) / n
  boundaryRate p x * n - log n - log (4 * π * x * √(1 - 2*x)) -
    (2 - 3*x) / (12*x*(1-2*x)) / n + 1 / (12*(n : ℝ)+1)

/-- At `n=2`, `p=32/33` and rival probabilities `q=1/66`, the uniform-tie error is `1/33`.
Equation (1) gives `c=8/17`, whose nearest half-integer is `c'=1/2`. Thus `1-2c'=0`, and the
printed lower bound in Theorem 3 is undefined: it takes the logarithm of zero and divides by zero.
Under Lean's conventions `log 0 = 0` and `a / 0 = 0`, the resulting expression strictly exceeds
the actual log-error, since `log(33/32) < 1/25`. This inequality concerns the totalized expression.
Sources: the example and the comparison under totalized arithmetic are derived here from Chan, Li
and Scornavacca, J. Math. Biol. 85 (2022), 22, Theorem 3 and Appendix A,
https://doi.org/10.1007/s00285-022-01786-4. -/
theorem two_draw_counterexample :
    let p : ℝ := 32/33
    let x := (round (2 * tieFrequency p) : ℝ) / 2
    (1-p)/2 = 1/66 ∧ errorProbability 2 p = 1/33 ∧ tieFrequency p = 8/17 ∧
      x = 1/2 ∧ 1-2*x = 0 ∧ log (33/32) < 1/25 ∧
        log (errorProbability 2 p) < stirlingLower 2 p := by
  have hs : √(((1-(32/33)) / (2*(32/33))) : ℝ) = 1/8 := by
    apply (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have hc : tieFrequency (32/33) = 8/17 := by rw [tieFrequency, hs]; norm_num
  have hr : round (2 * tieFrequency (32/33)) = 1 := by
    rw [hc, round_eq_iff]; norm_num [Set.mem_Ico]
  have he : errorProbability 2 (32/33) = 1/33 := by
    norm_num [errorProbability, sum_range_succ, Nat.choose, tieError]
  have hl := log_lt_sub_one_of_pos (x := (33/32 : ℝ)) (by norm_num) (by norm_num)
  have hl' : log (33/32) < 1/25 := by linarith
  refine ⟨by norm_num, he, hc, by norm_num [hr], by norm_num [hr], hl', ?_⟩
  rw [he, stirlingLower]
  norm_num [hr, boundaryRate, log_div, log_mul, log_pow] at hl' ⊢
  have h32 : log 32 = 5 * log 2 := by rw [show (32 : ℝ) = 2^5 by norm_num, log_pow]; norm_num
  have h66 : log 66 = log 2 + log 33 := by
    rw [show (66 : ℝ) = 2*33 by norm_num, log_mul] <;> norm_num
  linarith

end QuartetSummary
