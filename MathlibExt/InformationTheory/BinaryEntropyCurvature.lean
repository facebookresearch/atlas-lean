/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Sharp curvature of binary entropy about a fair bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.7(3), p. 135. The proposition states a quadratic order estimate. The series
expansion about one half is the classical Taylor series of binary entropy, credited to
Wikipedia, *Binary entropy function*, section "Taylor series" (not read; unverified). The
global upper bound $1-H_2(1/2-ε)≤4ε^2$ is the case $p=1/2-ε$ of the lower bound
$4p(1-p)\ln 2≤H(p,1-p)$ (natural logarithms) in F. Topsøe, "Bounds for entropy and divergence
for distributions over a two-element set", *J. Inequal. Pure Appl. Math.* 2(2) (2001),
Art. 25, Theorem 1.2, p. 2 (not read; unverified); the same article of Wikipedia states it in
its section "Bounds" (not read; unverified). The global lower bound
$(2/\ln 2)ε^2≤1-H_2(1/2-ε)$ is the case $Q=(1/2,1/2)$, $V=2ε$ of Pinsker's inequality
$D(P\|Q)≥V^2/2$, as stated in Topsøe (2001), (1.6), p. 2, using $D(P\|U_2)=\ln 2-H(P)$
(p. 5) (not read; unverified). The equality cases, the optimality and monotonicity statements
and the quartic remainder interval are derived here in bits, with natural logarithms used only
for conversion.
-/

open Real Set Filter
open scoped Topology

namespace MathlibExt.InformationTheory.BinaryEntropyCurvature

/-- **Entropy loss in bits.** For bias $0≤ε≤1/2$, take one minus the binary entropy of a
Bernoulli bit with success probability $1/2-ε$. Divide Mathlib's natural-log entropy by
$\ln 2$ to convert to base two. The formula is a real function; only the stated bias range
has this probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Definition 5.6 and Proposition 5.7(3), p. 135, use base-two entropy in the binary case.
This definition makes the unit conversion explicit. -/
@[expose] public noncomputable def deficit (ε : ℝ) := 1 - binEntropy (1 / 2 - ε) / log 2

private noncomputable def weight (k : ℕ) : ℝ := 1 / ((2 * k + 1) * (2 * k + 2))
private noncomputable def loss (x : ℝ) := log 2 - binEntropy ((1 - x) / 2)

private theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

private theorem summable_weight : Summable weight := by
  have h := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply h.of_nonneg_of_le (fun k ↦ (weight_pos k).le)
  intro k; dsimp [weight]; push_cast
  gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem interior_sum {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k ↦ weight k * x ^ (2 * k + 2)) (loss x) := by
  have ha : |x| < 1 := by rwa [abs_of_nonneg hx]
  have hb : |x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1 + x)]
  have h := (((hasSum_log_sub_log_of_abs_lt_one ha).mul_left x).sub
    (hasSum_pow_div_log_of_abs_lt_one hb)).mul_left (1 / 2 : ℝ)
  have hid : (1 / 2 : ℝ) * (x * (log (1 + x) - log (1 - x)) - -log (1 - x ^ 2)) = loss x := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, log_mul (by linarith) (by linarith)]
    simp only [loss, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def,
      show 1 - (1 - x) / 2 = (1 + x) / 2 by ring,
      log_div (by linarith : 1 - x ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      log_div (by linarith : 1 + x ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rw [← hid]; apply h.congr_fun; intro k
  change weight k * x ^ (2 * k + 2) = 1 / 2 *
    (x * (2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)) - (x ^ 2) ^ (k + 1) / ((k : ℝ) + 1))
  rw [← pow_mul, Nat.mul_add, Nat.mul_one, pow_add x (2 * k) 2, pow_succ x (2 * k)]
  unfold weight; field_simp; ring

private theorem endpoint : ∑' k, weight k = log 2 := by
  have lim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ)) (g := weight)
    (f := fun x k ↦ weight k * x ^ (2 * k + 2)) summable_weight (fun k ↦ by
      have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht.pow (2 * k + 2)).const_mul (weight k)) (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx k
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_pos k).le (pow_nonneg hx.1.le _))]
      exact mul_le_of_le_one_right (weight_pos k).le (pow_le_one₀ hx.1.le hx.2.le))
  have heq : (fun x ↦ ∑' k, weight k * x ^ (2 * k + 2)) =ᶠ[𝓝[<] (1 : ℝ)] loss := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (interior_sum hx.1.le hx.2).tsum_eq
  have hc : Continuous loss := by unfold loss; fun_prop
  exact tendsto_nhds_unique (lim.congr' heq) (by simpa [loss] using
    (hc.continuousAt.tendsto (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds)

private theorem series {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasSum (fun k ↦ weight k * x ^ (2 * k + 2)) (loss x) := by
  rcases hx.2.eq_or_lt with he | hl
  · subst x; simpa [loss, ← endpoint] using summable_weight.hasSum
  · exact interior_sum hx.1 hl

private theorem scaled (ε : ℝ) : deficit ε = loss (2 * ε) / log 2 := by
  rw [deficit, loss, sub_div, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    show (1 - 2 * ε) / 2 = 1 / 2 - ε by ring]

/-- **Positive even-power series on the closed bias interval.** For $0≤ε≤1/2$, the loss in
bits is a convergent series with term $(2ε)^{2k+2}/((2k+1)(2k+2)\ln 2)$, $k≥0$. The
assertion includes the deterministic bit $ε=1/2$, not just the open convergence interval.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Proposition 5.7(3), p. 135, states a $Θ(ε^2)$ loss, not these coefficients. The series
itself is the Taylor series of binary entropy about one half, as in Wikipedia, *Binary entropy
function*, section "Taylor series" (not read; unverified). The endpoint is obtained here by
summable domination and continuity. -/
public theorem expansion {ε : ℝ} (hε : ε ∈ Icc 0 (1 / 2)) :
    HasSum (fun k : ℕ ↦ (2 * ε) ^ (2 * k + 2) / ((2 * (k : ℝ) + 1) * (2 * k + 2) * log 2))
      (deficit ε) := by
  have h := (series (x := 2 * ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩).div_const (log 2)
  rw [scaled]; exact h.congr_fun fun k ↦ by dsimp [weight]; rw [div_mul_eq_div_div]; ring

private noncomputable def tail (m : ℕ) (x : ℝ) := ∑' k : ℕ, weight (k + m) * x ^ (2 * k)

private theorem tail_sum (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun k : ℕ ↦ weight (k + m) * x ^ (2 * k)) := by
  apply ((summable_nat_add_iff m).mpr summable_weight).of_nonneg_of_le
  · intro k; exact mul_nonneg (weight_pos _).le (pow_nonneg hx.1 _)
  · intro k; exact mul_le_of_le_one_right (weight_pos _).le (pow_le_one₀ hx.1 hx.2)

private theorem tail_strict (m : ℕ) : StrictMonoOn (tail m) (Icc 0 1) := by
  intro x hx y hy hxy
  apply (tail_sum m hx).tsum_lt_tsum (i := 1) _ _ (tail_sum m hy)
  · intro k; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le _) (weight_pos _).le
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by decide : 2 * 1 ≠ 0)) (weight_pos _)

private theorem tail_zero (m : ℕ) : tail m 0 = weight m := by
  unfold tail; rw [tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp

private theorem tail_step (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    tail m x = weight m + x ^ 2 * tail (m + 1) x := by
  rw [tail, (tail_sum m hx).tsum_eq_zero_add]; simp only [zero_add, mul_zero, pow_zero, mul_one]
  congr 1; rw [tail, ← tsum_mul_left]; apply tsum_congr; intro k
  rw [Nat.mul_add, Nat.mul_one, pow_add]; ring_nf

private theorem quadratic_form {ε : ℝ} (hε : ε ∈ Icc 0 (1 / 2)) :
    deficit ε = (4 * tail 0 (2 * ε) / log 2) * ε ^ 2 := by
  have h := (series (x := 2 * ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩).tsum_eq
  rw [scaled, ← h, tail, ← tsum_mul_left]
  simp_rw [pow_add]; rw [show (∑' k, weight k * ((2 * ε) ^ (2 * k) * (2 * ε) ^ 2)) =
    (2 * ε) ^ 2 * (∑' k, weight k * (2 * ε) ^ (2 * k)) by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring]
  simp only [Nat.add_zero]; rw [tsum_mul_left]; ring

private theorem tail_one : tail 0 1 = log 2 := by simpa [tail] using endpoint
private theorem log_pos' : 0 < log 2 := log_pos (by norm_num)

/-- **Sharp quadratic bounds with equality cases.** For every Bernoulli bias $0≤ε≤1/2$,
$(2/\ln 2)ε^2≤1-H_2(1/2-ε)≤4ε^2$. The lower equality occurs exactly at zero bias; the
upper equality occurs exactly at zero and half. Entropy is in bits, while $\ln$ is natural.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Proposition 5.7(3), p. 135, states only the $Θ(ε^2)$ law. The upper bound
$1-H_2(1/2-ε)≤4ε^2$ is the case $p=1/2-ε$ of F. Topsøe, "Bounds for entropy and divergence
for distributions over a two-element set", *J. Inequal. Pure Appl. Math.* 2(2) (2001),
Art. 25, Theorem 1.2, p. 2 (not read; unverified), also in Wikipedia, *Binary entropy
function*, section "Bounds" (not read; unverified). The lower bound
$(2/\ln 2)ε^2≤1-H_2(1/2-ε)$ is the case $Q=(1/2,1/2)$, $V=2ε$ of Pinsker's inequality
$D(P\|Q)≥V^2/2$, as stated in Topsøe (2001), (1.6), p. 2, using $D(P\|U_2)=\ln 2-H(P)$
(p. 5) (not read; unverified). All equality cases on the full closed interval are proved
here. -/
public theorem bounds {ε : ℝ} (hε : ε ∈ Icc 0 (1 / 2)) :
    2 / log 2 * ε ^ 2 ≤ deficit ε ∧ deficit ε ≤ 4 * ε ^ 2 ∧
      (deficit ε = 2 / log 2 * ε ^ 2 ↔ ε = 0) ∧
      (deficit ε = 4 * ε ^ 2 ↔ ε = 0 ∨ ε = 1 / 2) := by
  have hx : 2 * ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have z : (0 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have o : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have t0 : tail 0 0 = 1 / 2 := by norm_num [tail_zero, weight]
  have L := (tail_strict 0).monotoneOn z hx hx.1
  have U := (tail_strict 0).monotoneOn hx o hx.2
  rw [t0] at L; rw [tail_one] at U
  rw [quadratic_form hε]
  have lc : 2 / log 2 ≤ 4 * tail 0 (2 * ε) / log 2 := by gcongr; linarith
  have uc : 4 * tail 0 (2 * ε) / log 2 ≤ 4 := (div_le_iff₀ log_pos').mpr (by linarith)
  refine ⟨mul_le_mul_of_nonneg_right lc (sq_nonneg _),
    mul_le_mul_of_nonneg_right uc (sq_nonneg _), ?_⟩
  by_cases he : ε = 0
  · simp [he]
  have hp : 0 < ε ^ 2 := sq_pos_of_ne_zero he
  have hpos := lt_of_le_of_ne hε.1 (Ne.symm he)
  have ls := tail_strict 0 z hx (by linarith : 0 < 2 * ε)
  rw [t0] at ls
  have ltL : 2 / log 2 < 4 * tail 0 (2 * ε) / log 2 :=
    (div_lt_div_iff_of_pos_right log_pos').mpr (by linarith)
  simp only [he, false_or, iff_false]
  refine ⟨(mul_lt_mul_of_pos_right ltL hp).ne', ?_⟩
  constructor
  · intro eq; by_contra hn
    have us := tail_strict 0 hx o (by linarith [lt_of_le_of_ne hε.2 hn] : 2 * ε < 1)
    rw [tail_one] at us
    exact (div_lt_iff₀ log_pos').mpr (by linarith : 4 * tail 0 (2 * ε) < 4 * log 2) |>.ne
      (mul_left_inj' hp.ne' |>.mp eq)
  · intro eq; rw [eq, show 2 * (1 / 2 : ℝ) = 1 by norm_num, tail_one]; field_simp

/-- **Quartic remainder in bits.** After subtracting $(2/\ln 2)ε^2$, the deficit for
$0≤ε≤1/2$ lies between $(4/(3\ln 2))ε^4$ and $(16-8/\ln 2)ε^4$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Proposition 5.7(3), p. 135, gives a quadratic order bound. The explicit remainder
interval here comes from the positive tail of the series. -/
public theorem quartic {ε : ℝ} (hε : ε ∈ Icc 0 (1 / 2)) :
    let R := deficit ε - 2 / log 2 * ε ^ 2
    4 / (3 * log 2) * ε ^ 4 ≤ R ∧ R ≤ (16 - 8 / log 2) * ε ^ 4 := by
  intro R
  have hx : 2 * ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have o : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have z : (0 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h1 := tail_step 0 o; rw [tail_one] at h1; norm_num [weight] at h1
  have hl := (tail_strict 1).monotoneOn z hx hx.1
  have hu := (tail_strict 1).monotoneOn hx o hx.2
  norm_num [tail_zero, weight] at hl
  have he : R = (16 * tail 1 (2 * ε) / log 2) * ε ^ 4 := by
    dsimp [R]; rw [quadratic_form hε, tail_step 0 hx]; norm_num [weight]; ring
  rw [he]; constructor <;> apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ ε ^ 4)
  · rw [div_le_div_iff₀ (by positivity) log_pos']
    nlinarith [mul_le_mul_of_nonneg_right hl log_pos'.le]
  · rw [div_le_iff₀ log_pos']; field_simp; linarith

private theorem tail_limit (m : ℕ) : Tendsto (fun ε ↦ tail m (2 * ε)) (𝓝[>] 0) (𝓝 (weight m)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun ε k ↦ weight (k + m) * (2 * ε) ^ (2 * k)) (g := fun k ↦ weight (k + m) * 0 ^ (2 * k))
    ((summable_nat_add_iff m).mpr summable_weight) (fun k ↦ by
      have ht : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [mul_zero] using h0.const_mul (2 : ℝ)
      exact (ht.pow _).const_mul _) (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε k
      have he : 2 * ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_pos _).le (pow_nonneg he.1 _))]
      exact mul_le_of_le_one_right (weight_pos _).le (pow_le_one₀ he.1 he.2))
  change Tendsto _ _ (𝓝 (tail m 0)) at h; rwa [tail_zero] at h

/-- **The quadratic and quartic coefficients at a fair bit.** As positive bias tends to
zero, the loss in bits divided by $ε^2$ tends to $2/\ln 2$. After subtracting this quadratic
term, the remainder divided by $ε^4$ tends to $4/(3\ln 2)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Proposition 5.7(3), p. 135, states a quadratic order of vanishing. The two one-sided
normalized limits here identify the first two coefficients. -/
public theorem coefficients : Tendsto (fun ε ↦ deficit ε / ε ^ 2) (𝓝[>] 0) (𝓝 (2 / log 2)) ∧
    Tendsto (fun ε ↦ (deficit ε - 2 / log 2 * ε ^ 2) / ε ^ 4) (𝓝[>] 0) (𝓝 (4 / (3 * log 2))) := by
  have ev := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  constructor
  · have h := ((tail_limit 0).const_mul 4).div_const (log 2)
    norm_num [weight] at h; apply h.congr'
    filter_upwards [ev] with ε he
    rw [quadratic_form ⟨he.1.le, he.2.le⟩, mul_div_cancel_right₀ _ (pow_ne_zero _ he.1.ne')]
  · have h := ((tail_limit 1).const_mul 16).div_const (log 2)
    convert h.congr' (f₂ := fun ε ↦ (deficit ε - 2 / log 2 * ε ^ 2) / ε ^ 4) ?_ using 2
    · norm_num [weight]; ring
    · filter_upwards [ev] with ε he
      have hx : 2 * ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [he.1], by linarith [he.2]⟩
      rw [quadratic_form ⟨he.1.le, he.2.le⟩, tail_step 0 hx]
      norm_num [weight]; field_simp [he.1.ne', log_pos'.ne']; ring

/-- **Best global quadratic constants.** A real number $L$ is a valid lower coefficient
for the bit-entropy loss at every $0≤ε≤1/2$ exactly when $L≤2/\ln 2$. A real $U$ is a valid
upper coefficient on the same interval exactly when $4≤U$. Neither constant can be improved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Proposition 5.7(3), p. 135, gives the $Θ(ε^2)$ behavior. The optimality statements here
follow from the small-bias limit and the deterministic endpoint. -/
public theorem optimal (L U : ℝ) :
    ((∀ ε ∈ Icc (0 : ℝ) (1 / 2), L * ε ^ 2 ≤ deficit ε) ↔ L ≤ 2 / log 2) ∧
    ((∀ ε ∈ Icc (0 : ℝ) (1 / 2), deficit ε ≤ U * ε ^ 2) ↔ 4 ≤ U) := by
  refine ⟨⟨fun h ↦ ge_of_tendsto coefficients.1 ?_, fun h ε he ↦
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (bounds he).1⟩, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε he
    exact (le_div_iff₀ (sq_pos_of_pos he.1)).mpr (h ε ⟨he.1.le, he.2.le⟩)
  · refine ⟨fun h ↦ ?_, fun h ε he ↦
      (bounds he).2.1.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩
    have he := h (1 / 2) (by constructor <;> norm_num); norm_num [deficit] at he; linarith

/-- **Strict increase of the quadratic ratio.** For positive biases up to and including
$1/2$, the loss of entropy in bits divided by $ε^2$ is strictly increasing. Zero is not in
this domain: real division by zero would not give the limiting quadratic coefficient.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Proposition 5.7(3), p. 135, gives a quadratic order bound. Here positivity of the higher
even-power coefficients gives strict monotonicity. -/
public theorem ratio_increases : StrictMonoOn (fun ε ↦ deficit ε / ε ^ 2) (Ioc 0 (1 / 2)) := by
  intro ε hε η hη hlt
  change deficit ε / ε ^ 2 < deficit η / η ^ 2
  rw [quadratic_form ⟨hε.1.le, hε.2⟩, quadratic_form ⟨hη.1.le, hη.2⟩,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hε.1.ne'),
    mul_div_cancel_right₀ _ (pow_ne_zero _ hη.1.ne')]
  apply (div_lt_div_iff_of_pos_right log_pos').mpr
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact tail_strict 0 ⟨by linarith [hε.1], by linarith [hε.2]⟩
    ⟨by linarith [hη.1], by linarith [hη.2]⟩ (by linarith)

end MathlibExt.InformationTheory.BinaryEntropyCurvature
